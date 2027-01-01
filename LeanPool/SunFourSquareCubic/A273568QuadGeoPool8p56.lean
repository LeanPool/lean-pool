/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p56 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool56` for the quad geo pool8p56 case. -/
noncomputable abbrev gPool8p56_pool56_part_0000 : BasePool := (.leaf ⟨((7955, 5180, -3160), (-6020,
    6085, -5180), (-760, 6020, 7955)), 1, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0001 : BasePool := (.leaf ⟨((5075, 2900, 8120), (8620,
    -1925,
    -4700), (200, 9380, -3475)), 1, 0, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0002 : BasePool := (.node gPool8p56_pool56_part_0000
    gPool8p56_pool56_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0003 : BasePool := (.leaf ⟨((7955, -760, -6020), (-3160,
    7955,
    -5180), (5180, 6020, 6085)), 2, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0004 : BasePool := (.leaf ⟨((-235, 9920, -1280), (-9920,
    -395, -1240),
    (-1280, 1240, 9845)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0005 : BasePool := (.node gPool8p56_pool56_part_0003
    gPool8p56_pool56_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0006 : BasePool := (.node gPool8p56_pool56_part_0002
    gPool8p56_pool56_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0007 : BasePool := (.leaf ⟨((-965, 4220, -9020), (-5380,
    7405, 4040), (8380, 5240, 1555)), 3, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0008 : BasePool := (.leaf ⟨((-1915, -3380, -9220), (20,
    -9395,
    3440), (-9820, 640, 1805)), 3, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0009 : BasePool := (.node gPool8p56_pool56_part_0007
    gPool8p56_pool56_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0010 : BasePool := (.leaf ⟨((6005, -200, 8000), (-200,
    9995,
    400), (-8000, -400, 5995)), 3, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0011 : BasePool := (.leaf ⟨((-8555, -4960, 1520), (-4640,
    6005,
    -6520), (2320, -6280, -7435)), 4, 0, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0012 : BasePool := (.node gPool8p56_pool56_part_0010
    gPool8p56_pool56_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0013 : BasePool := (.node gPool8p56_pool56_part_0009
    gPool8p56_pool56_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0014 : BasePool := (.node gPool8p56_pool56_part_0006
    gPool8p56_pool56_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0015 : BasePool := (.leaf ⟨((-3465, 1470,
    9270), (9222, -1305, 3654), (1746, 9810, -903)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0016 : BasePool := (.leaf ⟨((4455, -3630, -8190),
    (-4602, -8775, 1386), (-7686, 3150, -5577)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0017 : BasePool := (.node gPool8p56_pool56_part_0015
    gPool8p56_pool56_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0018 : BasePool := (.leaf ⟨((-7545, -6030,
    2610), (-6282, 7785, -174), (-1926, -1770, -9657)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0019 : BasePool := (.leaf ⟨((-9783, -2010,
    594), (-2094, 9495, -2358), (-90, -2430, -9705)), 0, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0020 : BasePool := (.node gPool8p56_pool56_part_0018
    gPool8p56_pool56_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0021 : BasePool := (.node gPool8p56_pool56_part_0017
    gPool8p56_pool56_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0022 : BasePool := (.leaf ⟨((1593, 7710, -6174), (-2874,
    6345, 7182), (9450, 630, 3225)), 0, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0023 : BasePool := (.leaf ⟨((-8793, -4770, 174), (774,
    -1065, 9918), (-4710, 8730, 1305)), 0, 3, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0024 : BasePool := (.node gPool8p56_pool56_part_0022
    gPool8p56_pool56_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0025 : BasePool := (.leaf ⟨((393, 1926, -9810), (6030,
    7785,
    1770), (7974, -5982, -855)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0026 : BasePool := (.leaf ⟨((-2295,
    2202, -9486), (-9330, 2295, 2790), (2790, 9486, 1527)), 0, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0027 : BasePool := (.node gPool8p56_pool56_part_0025
    gPool8p56_pool56_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0028 : BasePool := (.node gPool8p56_pool56_part_0024
    gPool8p56_pool56_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0029 : BasePool := (.node gPool8p56_pool56_part_0021
    gPool8p56_pool56_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0030 : BasePool := (.node gPool8p56_pool56_part_0014
    gPool8p56_pool56_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0031 : BasePool := (.leaf ⟨((245, 8120, -5840), (4280,
    -5365, -7280), (-9040, -2320, -3605)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0032 : BasePool := (.leaf ⟨((-6805, 3280, -6560), (3280,
    9365, 1280), (6560, -1280, -7445)), 4, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0033 : BasePool := (.node gPool8p56_pool56_part_0031
    gPool8p56_pool56_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0034 : BasePool := (.leaf ⟨((-5481, 5742, -6090), (-7542,
    -231, 6570), (3630, 8190, 4455)), 0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0035 : BasePool := (.leaf ⟨((-1305, -8490, 5130), (-174,
    5193, 8550), (-9918, 1026, -825)), 0, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0036 : BasePool := (.node gPool8p56_pool56_part_0034
    gPool8p56_pool56_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0037 : BasePool := (.node gPool8p56_pool56_part_0033
    gPool8p56_pool56_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0038 : BasePool := (.leaf ⟨((2295, 7830, -5790), (1278,
    5655, 8154), (9654, -2610, 297)), 0, 2, 22,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0039 : BasePool := (.leaf ⟨((-8169, 630, 5742), (4770,
    6345,
    6090), (-3258, 7710, -5481)), 0, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0040 : BasePool := (.node gPool8p56_pool56_part_0038
    gPool8p56_pool56_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0041 : BasePool := (.leaf ⟨((9657, -1926, -1770), (2610,
    7545, 6030), (174, -6282, 7785)), 0, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0042 : BasePool := (.leaf ⟨((-1767, 8406, -5130), (8910,
    -855, -4470), (-4194, -5358, -7335)), 0, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0043 : BasePool := (.node gPool8p56_pool56_part_0041
    gPool8p56_pool56_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0044 : BasePool := (.node gPool8p56_pool56_part_0040
    gPool8p56_pool56_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0045 : BasePool := (.node gPool8p56_pool56_part_0037
    gPool8p56_pool56_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0046 : BasePool := (.leaf ⟨((-1929, 5922, 7830), (378,
    -7929, 6090), (9810, 1470, 1305)), 0,
    4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0047 : BasePool := (.leaf ⟨((5607, 774, 8250), (-450,
    9975,
    -630), (-8274, -18, 5625)), 0, 4, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0048 : BasePool := (.node gPool8p56_pool56_part_0046
    gPool8p56_pool56_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0049 : BasePool := (.leaf ⟨((2985, -6930, -6570), (9306,
    567, 3630), (-2142, -7194, 6615)), 0, 4,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0050 : BasePool := (.leaf ⟨((-7143, -1026, -6930), (2790,
    -9495, -1470), (-6426, -2982, 7065)), 0, 4, 21,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0051 : BasePool := (.node gPool8p56_pool56_part_0049
    gPool8p56_pool56_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0052 : BasePool := (.node gPool8p56_pool56_part_0048
    gPool8p56_pool56_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0053 : BasePool := (.leaf ⟨((-8679, 4122, 2790), (-1422,
    3321, -9330), (-4770, -8490,
    -2295)), 0, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0054 : BasePool := (.leaf ⟨((-9495, -3150, -150), (630,
    -2361, 9702), (-3090, 9198,
    2439)), 0, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0055 : BasePool := (.node gPool8p56_pool56_part_0053
    gPool8p56_pool56_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0056 : BasePool := (.leaf ⟨((-1305, 5130, 8490), (2610,
    8439, -4698), (-9570, 1602,
    -2439)), 0, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0057 : BasePool := (.leaf ⟨((-2439, -1602, -9570),
    (-4698,
    -8439, 2610), (-8490, 5130,
    1305)), 0, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0058 : BasePool := (.node gPool8p56_pool56_part_0056
    gPool8p56_pool56_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0059 : BasePool := (.node gPool8p56_pool56_part_0055
    gPool8p56_pool56_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0060 : BasePool := (.node gPool8p56_pool56_part_0052
    gPool8p56_pool56_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0061 : BasePool := (.node gPool8p56_pool56_part_0045
    gPool8p56_pool56_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0062 : BasePool := (.node gPool8p56_pool56_part_0030
    gPool8p56_pool56_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0063 : BasePool := (.leaf ⟨((1929, -378, -9810),
    (5922, -7929, 1470), (-7830, -6090, -1305)), 0, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0064 : BasePool := (.leaf ⟨((3879, 9222, -90), (6978,
    -2871, 6570), (6030, -2610, -7545)), 0, 1, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0065 : BasePool := (.node gPool8p56_pool56_part_0063
    gPool8p56_pool56_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0066 : BasePool := (.leaf ⟨((-279, 3870, -9222),
    (7830, -5655, -2610), (-6222, -7290, -2871)), 0, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0067 : BasePool := (.leaf ⟨((903, -9270, 3654),
    (-1746, 3465, 9222), (-9810, -1470, -1305)), 0, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0068 : BasePool := (.node gPool8p56_pool56_part_0066
    gPool8p56_pool56_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0069 : BasePool := (.node gPool8p56_pool56_part_0065
    gPool8p56_pool56_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0070 : BasePool := (.leaf ⟨((-2871,
    -8250, 4878), (9570, -2745, 990), (522, 4950, 8679)), 0, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0071 : BasePool := (.leaf ⟨((5415, 8406,
    -342), (7470, -4617, 4794), (3870, -2850, -8775)), 0, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0072 : BasePool := (.node gPool8p56_pool56_part_0070
    gPool8p56_pool56_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0073 : BasePool := (.leaf ⟨((1305, 1470,
    9810), (-6090, 7929, -378), (-7830, -5922, 1929)), 0, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0074 : BasePool := (.leaf ⟨((-2295, -66, -9738),
    (-8490, -4887, 2034), (-4770, 8730, 1065)), 0, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0075 : BasePool := (.node gPool8p56_pool56_part_0073
    gPool8p56_pool56_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0076 : BasePool := (.node gPool8p56_pool56_part_0072
    gPool8p56_pool56_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0077 : BasePool := (.node gPool8p56_pool56_part_0069
    gPool8p56_pool56_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0078 : BasePool := (.leaf ⟨((585, 1998, -9786), (-1530,
    9705, 1890), (9870, 1386, 873)), 0, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0079 : BasePool := (.leaf ⟨((-7065,
    -6930, 1470), (4662, -2985, 8334), (-5334, 6570, 5337)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0080 : BasePool := (.node gPool8p56_pool56_part_0078
    gPool8p56_pool56_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0081 : BasePool := (.leaf ⟨((-6615, 1038, 7434), (4470,
    8505, 2790), (-6030, 5166, -6087)), 0, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0082 : BasePool := (.leaf ⟨((-3595, 3440, -8680), (7792,
    -4019, -4820), (-5144, -8492, -1235)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0083 : BasePool := (.node gPool8p56_pool56_part_0081
    gPool8p56_pool56_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0084 : BasePool := (.node gPool8p56_pool56_part_0080
    gPool8p56_pool56_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0085 : BasePool := (.leaf ⟨((-3829, 6128, 6920), (-9040,
    -4045, -1420), (1928, -6796, 7085)), 1, 1, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0086 : BasePool := (.leaf ⟨((-9325, -3100, 1880), (2012,
    -109, 9800), (-3016, 9512, 725)), 1, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0087 : BasePool := (.node gPool8p56_pool56_part_0085
    gPool8p56_pool56_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0088 : BasePool := (.leaf ⟨((1165, -9380, 3280), (9892,
    781,
    -1280), (944, 3392, 9365)), 1, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0089 : BasePool := (.leaf ⟨((8459, -3088, -4360), (-3440,
    -9395, -20), (-4088, 1516, -9005)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0090 : BasePool := (.node gPool8p56_pool56_part_0088
    gPool8p56_pool56_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0091 : BasePool := (.node gPool8p56_pool56_part_0087
    gPool8p56_pool56_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0092 : BasePool := (.node gPool8p56_pool56_part_0084
    gPool8p56_pool56_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0093 : BasePool := (.node gPool8p56_pool56_part_0077
    gPool8p56_pool56_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0094 : BasePool := (.leaf ⟨((-2317, 6944, -6820), (-6944,
    3733, 6160), (6820, 6160,
    3955)), 1, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0095 : BasePool := (.leaf ⟨((6635, 4880, -5680), (-7088,
    6541, -2660), (2416, 5788, 7795)),
    1, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0096 : BasePool := (.node gPool8p56_pool56_part_0094
    gPool8p56_pool56_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0097 : BasePool := (.leaf ⟨((7867, 5380, -3044), (5900,
    -8005, 1100), (-1844, -2660,
    -9467)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0098 : BasePool := (.leaf ⟨((-3277, 4640, -8236), (-8000,
    -6005, -200), (-5036, 6520,
    5677)), 1, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0099 : BasePool := (.node gPool8p56_pool56_part_0097
    gPool8p56_pool56_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0100 : BasePool := (.node gPool8p56_pool56_part_0096
    gPool8p56_pool56_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0101 : BasePool := (.leaf ⟨((-6293, 2320, -7424), (-3440,
    -9395, -20),
    (-6976, 2540, 6707)), 1, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0102 : BasePool := (.leaf ⟨((-6899, 1060, 7168), (7132,
    -755, 6976), (1280,
    9920, -235)), 1, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0103 : BasePool := (.node gPool8p56_pool56_part_0101
    gPool8p56_pool56_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0104 : BasePool := (.leaf ⟨((5971, -4940, 6328), (-7028,
    595, 7096), (-3880,
    -8680, -3115)), 1, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0105 : BasePool := (.leaf ⟨((-3373, -7960, 5036), (-9320,
    3595, -560), (-1364,
    -4880, -8627)), 1, 2, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0106 : BasePool := (.node gPool8p56_pool56_part_0104
    gPool8p56_pool56_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0107 : BasePool := (.node gPool8p56_pool56_part_0103
    gPool8p56_pool56_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0108 : BasePool := (.node gPool8p56_pool56_part_0100
    gPool8p56_pool56_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0109 : BasePool := (.leaf ⟨((1747, 7960, -5804), (-9800,
    2005, -200), (1004, 5720, 8147)), 1, 2, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0110 : BasePool := (.leaf ⟨((-1595, 580, -9860), (-5044,
    -8635,
    308), (-8492, 5020, 1669)), 1, 2, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0111 : BasePool := (.node gPool8p56_pool56_part_0109
    gPool8p56_pool56_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0112 : BasePool := (.leaf ⟨((-6355, 4820, -6040), (7316,
    1235,
    -6712), (-2488, -8680, -4309)), 1, 2, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0113 : BasePool := (.leaf ⟨((-6805, -5680, 4640), (2864,
    -7885,
    -5452), (6752, -2380, 6989)), 1, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0114 : BasePool := (.node gPool8p56_pool56_part_0112
    gPool8p56_pool56_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0115 : BasePool := (.node gPool8p56_pool56_part_0111
    gPool8p56_pool56_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0116 : BasePool := (.leaf ⟨((2059, 5800, 7888),
    (-5288, -6125, 5884), (8240, -5380, 1805)), 1, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0117 : BasePool := (.leaf ⟨((7693, 6160, -1724), (2000,
    245, 9800), (6076, -7880, -1043)), 1, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0118 : BasePool := (.node gPool8p56_pool56_part_0116
    gPool8p56_pool56_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0119 : BasePool := (.leaf ⟨((-493, -7300, 6824), (-9860,
    -755, -1520), (1624, -6800, -7157)), 1, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0120 : BasePool := (.leaf ⟨((-5125, -5620, 6500), (-284,
    7675,
    6412), (-8588, 3100, -4091)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0121 : BasePool := (.node gPool8p56_pool56_part_0119
    gPool8p56_pool56_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0122 : BasePool := (.node gPool8p56_pool56_part_0118
    gPool8p56_pool56_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0123 : BasePool := (.node gPool8p56_pool56_part_0115
    gPool8p56_pool56_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0124 : BasePool := (.node gPool8p56_pool56_part_0108
    gPool8p56_pool56_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0125 : BasePool := (.node gPool8p56_pool56_part_0093
    gPool8p56_pool56_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0126 : BasePool := (.node gPool8p56_pool56_part_0062
    gPool8p56_pool56_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0127 : BasePool := (.leaf ⟨((7469, 2900, -5992), (-6508,
    5075, -5656), (1400, 8120, 5675)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0128 : BasePool := (.leaf ⟨((-251, 1180, -9932), (-9068,
    4165, 724), (4220, 9020, 965)), 1, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0129 : BasePool := (.node gPool8p56_pool56_part_0127
    gPool8p56_pool56_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0130 : BasePool := (.leaf ⟨((-493, -580, -9976), (6020,
    7955, -760), (7976, -6040, -43)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0131 : BasePool := (.leaf ⟨((-5333, 4360, -7256), (-2600,
    -9005, -3500), (-8056, 20, 5933)), 1, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0132 : BasePool := (.node gPool8p56_pool56_part_0130
    gPool8p56_pool56_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0133 : BasePool := (.node gPool8p56_pool56_part_0129
    gPool8p56_pool56_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0134 : BasePool := (.leaf ⟨((-1165, 9380, -3280), (-3676,
    -3475, -8632), (-9232, 200, 3851)), 1, 3, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0135 : BasePool := (.leaf ⟨((725, 8120, -5800), (7064,
    -4525, -5452), (-7048, -3700, -6061)), 1, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0136 : BasePool := (.node gPool8p56_pool56_part_0134
    gPool8p56_pool56_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0137 : BasePool := (.leaf ⟨((-6643, 1724, 7280), (-4676,
    6643, -5840), (-5840, -7280, -3605)), 1, 4, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0138 : BasePool := (.leaf ⟨((-8581, -2092, 4700), (-3940,
    -3205, -8620), (3308, -9244, 1925)), 1, 4, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0139 : BasePool := (.node gPool8p56_pool56_part_0137
    gPool8p56_pool56_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0140 : BasePool := (.node gPool8p56_pool56_part_0136
    gPool8p56_pool56_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0141 : BasePool := (.node gPool8p56_pool56_part_0133
    gPool8p56_pool56_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0142 : BasePool := (.leaf ⟨((9325, 3100, -1880), (-2332,
    9101, 3440), (2776, -2768,
    9205)), 1, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0143 : BasePool := (.leaf ⟨((-5333, -7256, 4360), (-8056,
    5933, 20), (-2600, -3500,
    -9005)), 1, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0144 : BasePool := (.node gPool8p56_pool56_part_0142
    gPool8p56_pool56_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0145 : BasePool := (.leaf ⟨((-3853, 4004, -8320), (-8996,
    403, 4360), (2080,
    9160, 3445)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0146 : BasePool := (.leaf ⟨((4525, 3256, 8308), (-8120,
    5365, 2320), (-3700, -7792,
    5069)), 1, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0147 : BasePool := (.node gPool8p56_pool56_part_0145
    gPool8p56_pool56_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0148 : BasePool := (.node gPool8p56_pool56_part_0144
    gPool8p56_pool56_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0149 : BasePool := (.leaf ⟨((1555, -4040, -9020), (-3560,
    -8747, 3304),
    (-9220, 2696, -2797)), 1, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0150 : BasePool := (.leaf ⟨((-3245, 52, -9464), (-7540,
    -6061, 2552), (-5720,
    7960, 2005)), 1, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0151 : BasePool := (.node gPool8p56_pool56_part_0149
    gPool8p56_pool56_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0152 : BasePool := (.leaf ⟨((5645, 4892, 6656), (6940,
    -7181, -608), (4480,
    4960, -7445)), 1, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0153 : BasePool := (.leaf ⟨((-9365, -1856, 2992), (1280,
    -9715, -2020), (3280,
    -1508, 9331)), 1, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0154 : BasePool := (.node gPool8p56_pool56_part_0152
    gPool8p56_pool56_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0155 : BasePool := (.node gPool8p56_pool56_part_0151
    gPool8p56_pool56_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0156 : BasePool := (.node gPool8p56_pool56_part_0148
    gPool8p56_pool56_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0157 : BasePool := (.node gPool8p56_pool56_part_0141
    gPool8p56_pool56_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0158 : BasePool := (.leaf ⟨((5075, -1624, 8468),
    (7880, -3115, -5320), (3500, 9368, -301)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0159 : BasePool := (.leaf ⟨((-4045, 3980, 8240), (1420,
    -8627, 4864), (9040, 3136, 2923)), 1, 5, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0160 : BasePool := (.node gPool8p56_pool56_part_0158
    gPool8p56_pool56_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0161 : BasePool := (.leaf ⟨((-2605, 5288, 8084), (-3560,
    -8309, 4288), (8980, -1760, 4045)), 1, 5, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0162 : BasePool := (.leaf ⟨((1595, -580, 9860), (7540,
    6523,
    -836), (-6380, 7564, 1477)), 1, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0163 : BasePool := (.node gPool8p56_pool56_part_0161
    gPool8p56_pool56_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0164 : BasePool := (.node gPool8p56_pool56_part_0160
    gPool8p56_pool56_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0165 : BasePool := (.leaf ⟨((4085, 9128, -304),
    (7720, -3629, -5228), (-4880, 1900, -8525)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0166 : BasePool := (.leaf ⟨((-2995, 7412, -6016),
    (9460, 1459, -2912), (-1280, -6560, -7445)), 1, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0167 : BasePool := (.node gPool8p56_pool56_part_0165
    gPool8p56_pool56_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0168 : BasePool := (.leaf ⟨((8275, -4616,
    -3212), (-1880, 3115, -9320), (5300, 8312, 1709)), 1, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0169 : BasePool := (.leaf ⟨((-7685, -4292,
    4756), (-4820, -1019, -8708), (4220, -8980, -1285)), 1, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0170 : BasePool := (.node gPool8p56_pool56_part_0168
    gPool8p56_pool56_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0171 : BasePool := (.node gPool8p56_pool56_part_0167
    gPool8p56_pool56_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0172 : BasePool := (.node gPool8p56_pool56_part_0164
    gPool8p56_pool56_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0173 : BasePool := (.leaf ⟨((8525, 4448, -2764), (4000,
    -8939, -2048), (-3380, 640, -9395)), 1, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0174 : BasePool := (.leaf ⟨((5755, -3620, -7340), (6700,
    7237, 1684), (4700, -5884, 6587)), 1, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0175 : BasePool := (.node gPool8p56_pool56_part_0173
    gPool8p56_pool56_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0176 : BasePool := (.leaf ⟨((-205, -5068, 8624), (-6860,
    6349, 3568), (-7280, -5840, -3605)), 1, 6, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0177 : BasePool := (.leaf ⟨((-3205, 4532, 8324), (-6140,
    5701, -5468), (-7220, -6860, 955)), 1, 6, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0178 : BasePool := (.node gPool8p56_pool56_part_0176
    gPool8p56_pool56_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0179 : BasePool := (.node gPool8p56_pool56_part_0175
    gPool8p56_pool56_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0180 : BasePool := (.leaf ⟨((-3853, 6896, -6140), (9104,
    3947, -1280), (1540, -6080,
    -7795)), 2, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0181 : BasePool := (.leaf ⟨((5755, -260, 8180), (5972,
    6971,
    -3980), (-5596, 7172, 4165)),
    2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0182 : BasePool := (.node gPool8p56_pool56_part_0180
    gPool8p56_pool56_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0183 : BasePool := (.leaf ⟨((109, 1912, -9820), (-6520,
    -7435, -1520), (-7588, 6416,
    1165)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0184 : BasePool := (.leaf ⟨((-5965, 6380, -4880), (7148,
    6989, 400), (3664, -3248, -8725)),
    2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0185 : BasePool := (.node gPool8p56_pool56_part_0183
    gPool8p56_pool56_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0186 : BasePool := (.node gPool8p56_pool56_part_0182
    gPool8p56_pool56_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0187 : BasePool := (.node gPool8p56_pool56_part_0179
    gPool8p56_pool56_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0188 : BasePool := (.node gPool8p56_pool56_part_0172
    gPool8p56_pool56_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0189 : BasePool := (.node gPool8p56_pool56_part_0157
    gPool8p56_pool56_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0190 : BasePool := (.leaf ⟨((3731, -3292, 8680), (2980,
    -8435, -4480), (8792, 4256, -2165)), 2, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0191 : BasePool := (.leaf ⟨((1723, -836, -9820), (-9836,
    -773, -1660), (-620, 9940, -955)), 2, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0192 : BasePool := (.node gPool8p56_pool56_part_0190
    gPool8p56_pool56_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0193 : BasePool := (.leaf ⟨((-4597, 1904, 8680),
    (-7504, 4403, -4940), (-4760, -8780, -595)), 2, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0194 : BasePool := (.leaf ⟨((-4469, 8008, -4000),
    (8840, 3245, -3380), (-1408, -5044, -8525)), 2, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0195 : BasePool := (.node gPool8p56_pool56_part_0193
    gPool8p56_pool56_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0196 : BasePool := (.node gPool8p56_pool56_part_0192
    gPool8p56_pool56_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0197 : BasePool := (.leaf ⟨((-8275,
    200, 5620), (3112, 8491, 4280), (-4684, 5288, -7085)), 2, 1, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0198 : BasePool := (.leaf ⟨((-811, 8600,
    -5048), (2552, 5075, 8236), (9640, -620, -2605)), 2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0199 : BasePool := (.node gPool8p56_pool56_part_0197
    gPool8p56_pool56_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0200 : BasePool := (.leaf ⟨((9523, 2380,
    -1936), (1100, 3245, 9400), (2864, -9160, 2827)), 2, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0201 : BasePool := (.leaf ⟨((-8203, -3280, 4696),
    (-2960, -4595, -8380), (4904, -8260, 2797)), 2, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0202 : BasePool := (.node gPool8p56_pool56_part_0200
    gPool8p56_pool56_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0203 : BasePool := (.node gPool8p56_pool56_part_0199
    gPool8p56_pool56_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0204 : BasePool := (.node gPool8p56_pool56_part_0196
    gPool8p56_pool56_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0205 : BasePool := (.leaf ⟨((-3475, 8120, -4700), (7624,
    5365, 3632), (5468, -2320, -8051)), 2, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0206 : BasePool := (.leaf ⟨((8939, -640, -4448), (-2048,
    -9395, -2764), (-4000, 3380, -8525)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0207 : BasePool := (.node gPool8p56_pool56_part_0205
    gPool8p56_pool56_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0208 : BasePool := (.leaf ⟨((-2957, -6020, 7424), (-4220,
    7795, 4640), (-8576, -1760, -4843)), 2, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0209 : BasePool := (.leaf ⟨((-2699, 5320, -8032), (8968,
    4435, -76), (3520, -7220, -5965)), 2, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0210 : BasePool := (.node gPool8p56_pool56_part_0208
    gPool8p56_pool56_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0211 : BasePool := (.node gPool8p56_pool56_part_0207
    gPool8p56_pool56_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0212 : BasePool := (.leaf ⟨((-2629, -7540, 6028), (9628,
    -1595, 2204), (-700, 6380, 7675)), 2, 2,
    20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0213 : BasePool := (.leaf ⟨((109, -9800, 2012), (9512,
    725,
    3016), (-3100, 1880, 9325)), 2, 2, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0214 : BasePool := (.node gPool8p56_pool56_part_0212
    gPool8p56_pool56_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0215 : BasePool := (.leaf ⟨((1613, -8620, 4816), (6740,
    -2605, -6920), (7216, 4360, 5387)), 2, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0216 : BasePool := (.leaf ⟨((-1165, 1520, 9820), (-6416,
    7435, -1912), (-7588, -6520, 109)), 2, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0217 : BasePool := (.node gPool8p56_pool56_part_0215
    gPool8p56_pool56_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0218 : BasePool := (.node gPool8p56_pool56_part_0214
    gPool8p56_pool56_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0219 : BasePool := (.node gPool8p56_pool56_part_0211
    gPool8p56_pool56_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0220 : BasePool := (.node gPool8p56_pool56_part_0204
    gPool8p56_pool56_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0221 : BasePool := (.leaf ⟨((-4997, -4820, -7204), (5380,
    4795, -6940), (6796, -7340,
    197)), 2, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0222 : BasePool := (.leaf ⟨((-7685, 580, 6380), (-6196,
    -3205, -7172), (1628, -9460, 2821)),
    2, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0223 : BasePool := (.node gPool8p56_pool56_part_0221
    gPool8p56_pool56_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0224 : BasePool := (.leaf ⟨((-3539, -8120, 4652), (1352,
    -5365, -8336), (9260, -2320,
    2995)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0225 : BasePool := (.leaf ⟨((-6293, 2320, 7424), (-3440,
    -9395, 20), (6976, -2540, 6707)),
    2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0226 : BasePool := (.node gPool8p56_pool56_part_0224
    gPool8p56_pool56_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0227 : BasePool := (.node gPool8p56_pool56_part_0223
    gPool8p56_pool56_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0228 : BasePool := (.leaf ⟨((3205, 2020, 9260), (-7916,
    -4805, 3788), (5212, -8540,
    59)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0229 : BasePool := (.leaf ⟨((-5261, 3520, 7748), (-2048,
    -9365, 2864), (8260, -80, 5645)), 2,
    3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0230 : BasePool := (.node gPool8p56_pool56_part_0228
    gPool8p56_pool56_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0231 : BasePool := (.leaf ⟨((3323, 140, 9436), (8260,
    4795,
    -2980), (-4564, 8780, 1477)), 2,
    3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0232 : BasePool := (.leaf ⟨((-493, 6020, -7976), (580,
    -7955, -6040), (-9976, -760, 43)), 2, 3, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0233 : BasePool := (.node gPool8p56_pool56_part_0231
    gPool8p56_pool56_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0234 : BasePool := (.node gPool8p56_pool56_part_0230
    gPool8p56_pool56_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0235 : BasePool := (.node gPool8p56_pool56_part_0227
    gPool8p56_pool56_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0236 : BasePool := (.leaf ⟨((-5075, -8120, 2900), (4664,
    245, 8848), (-7252, 5840,
    3661)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0237 : BasePool := (.leaf ⟨((-4595, -8480, 2660), (8576,
    -3445, 3832), (-2332, 4040,
    8851)), 2, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0238 : BasePool := (.node gPool8p56_pool56_part_0236
    gPool8p56_pool56_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0239 : BasePool := (.leaf ⟨((4165, 2380, 8780), (1724,
    9275,
    -3332), (-8932, 2900,
    3451)), 2, 3, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0240 : BasePool := (.leaf ⟨((5893, -2540, 7676), (7300,
    5755, -3700), (-3476, 7780,
    5243)), 2, 3, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0241 : BasePool := (.node gPool8p56_pool56_part_0239
    gPool8p56_pool56_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0242 : BasePool := (.node gPool8p56_pool56_part_0238
    gPool8p56_pool56_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0243 : BasePool := (.leaf ⟨((-109, -7588, 6520), (-9820,
    -1165, -1520),
    (1912, -6416, -7435)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0244 : BasePool := (.leaf ⟨((-9595, -1540, 2380), (-812,
    9541, 2900),
    (-2716, 2588, -9275)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0245 : BasePool := (.node gPool8p56_pool56_part_0243
    gPool8p56_pool56_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0246 : BasePool := (.leaf ⟨((6779, 7028, -2180), (-4220,
    1285,
    -8980), (-6028, 7004, 3835)), 2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0247 : BasePool := (.leaf ⟨((8075, 5600, -1880), (-5312,
    5491,
    -6460), (-2584, 6212, 7405)), 2, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0248 : BasePool := (.node gPool8p56_pool56_part_0246
    gPool8p56_pool56_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0249 : BasePool := (.node gPool8p56_pool56_part_0245
    gPool8p56_pool56_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0250 : BasePool := (.node gPool8p56_pool56_part_0242
    gPool8p56_pool56_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0251 : BasePool := (.node gPool8p56_pool56_part_0235
    gPool8p56_pool56_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0252 : BasePool := (.node gPool8p56_pool56_part_0220
    gPool8p56_pool56_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0253 : BasePool := (.node gPool8p56_pool56_part_0189
    gPool8p56_pool56_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0254 : BasePool := (.node gPool8p56_pool56_part_0126
    gPool8p56_pool56_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0255 : BasePool := (.leaf ⟨((-725, -1400, -9880), (-9512,
    3091, 260), (3016, 9412, -1555)), 2, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0256 : BasePool := (.leaf ⟨((-3323, 4564, -8260), (9436,
    1477, -2980), (-140, -8780, -4795)), 2, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0257 : BasePool := (.node gPool8p56_pool56_part_0255
    gPool8p56_pool56_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0258 : BasePool := (.leaf ⟨((-4499, 2632, 8540), (280,
    -9515, 3080), (8932, 1624, 4205)), 2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0259 : BasePool := (.leaf ⟨((-499, 9632, -2660), (-4480,
    2165, 8680), (8932, 1624, 4205)), 2, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0260 : BasePool := (.node gPool8p56_pool56_part_0258
    gPool8p56_pool56_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0261 : BasePool := (.node gPool8p56_pool56_part_0257
    gPool8p56_pool56_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0262 : BasePool := (.leaf ⟨((1555, -5240, -8380), (4792,
    7819, -4000), (8644, -3392, 3725)), 2, 4,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0263 : BasePool := (.leaf ⟨((-9715, -580, 2320), (-188,
    -9491, -3160), (2384, -3112, 9205)), 2, 4, 22,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0264 : BasePool := (.node gPool8p56_pool56_part_0262
    gPool8p56_pool56_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0265 : BasePool := (.leaf ⟨((-3763, -8116, 4480), (4684,
    -5837, -6640), (8000, -400, 5995)), 2, 4,
    23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0266 : BasePool := (.leaf ⟨((8275, 3112, -4684), (200,
    -8491, -5288), (-5620, 4280, -7085)), 2, 5, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0267 : BasePool := (.node gPool8p56_pool56_part_0265
    gPool8p56_pool56_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0268 : BasePool := (.node gPool8p56_pool56_part_0264
    gPool8p56_pool56_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0269 : BasePool := (.node gPool8p56_pool56_part_0261
    gPool8p56_pool56_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0270 : BasePool := (.leaf ⟨((-1925, 5764, -7948), (-8620,
    2885, 4180), (4700, 7652,
    4411)), 2, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0271 : BasePool := (.leaf ⟨((-205, 7280, -6860), (-7280,
    4597, 5096), (6860, 5096, 5203)),
    2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0272 : BasePool := (.node gPool8p56_pool56_part_0270
    gPool8p56_pool56_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0273 : BasePool := (.leaf ⟨((6395, -4180, 6460), (2660,
    9083, 3244), (-7220, -356, 6917)),
    2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0274 : BasePool := (.leaf ⟨((2605, 5932, -7624), (-7340,
    6349, 2432), (6280, 4960, 6005)), 2, 5, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0275 : BasePool := (.node gPool8p56_pool56_part_0273
    gPool8p56_pool56_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0276 : BasePool := (.node gPool8p56_pool56_part_0272
    gPool8p56_pool56_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0277 : BasePool := (.leaf ⟨((1525, -7664, 6248), (-4880,
    4915, 7220), (-8600, -4148,
    -2989)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0278 : BasePool := (.leaf ⟨((7675, -4388, -4684), (-3500,
    3259, -8788), (5380, 8380,
    965)), 2, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0279 : BasePool := (.node gPool8p56_pool56_part_0277
    gPool8p56_pool56_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0280 : BasePool := (.leaf ⟨((-9595, 812, 2716), (-1540,
    -9541, -2588), (2380,
    -2900, 9275)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0281 : BasePool := (.leaf ⟨((1555, -9512, 2684), (-9640,
    -2059, -1712), (2180,
    -2320, -9485)), 2, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0282 : BasePool := (.node gPool8p56_pool56_part_0280
    gPool8p56_pool56_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0283 : BasePool := (.node gPool8p56_pool56_part_0279
    gPool8p56_pool56_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0284 : BasePool := (.node gPool8p56_pool56_part_0276
    gPool8p56_pool56_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0285 : BasePool := (.node gPool8p56_pool56_part_0269
    gPool8p56_pool56_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0286 : BasePool := (.leaf ⟨((5435, -4564, -7052),
    (-7580, 955, -6460), (3620, 8852, -2939)), 2, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0287 : BasePool := (.leaf ⟨((1675, -392, -9856),
    (-9800, 1069, -1708), (1120, 9940, -205)), 2, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0288 : BasePool := (.node gPool8p56_pool56_part_0286
    gPool8p56_pool56_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0289 : BasePool := (.leaf ⟨((955, 1660, -9820),
    (-9940, 773, -836), (620, 9836, 1723)), 2, 5, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0290 : BasePool := (.leaf ⟨((5165, 7832, -3476), (-7480,
    6101, 2632), (4180, 1240, 9005)), 2, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0291 : BasePool := (.node gPool8p56_pool56_part_0289
    gPool8p56_pool56_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0292 : BasePool := (.node gPool8p56_pool56_part_0288
    gPool8p56_pool56_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0293 : BasePool := (.leaf ⟨((4205, -7588, 4984),
    (4060, -3341, -8512), (8120, 5600, 1675)), 2, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0294 : BasePool := (.leaf ⟨((-3595, 2456, -9008), (9320,
    365, -3620), (-560, -9692, -2419)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0295 : BasePool := (.node gPool8p56_pool56_part_0293
    gPool8p56_pool56_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0296 : BasePool := (.leaf ⟨((1555, -6404, -7528),
    (-9220, 1805, -3440), (3560, 7472, -5621)), 2, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0297 : BasePool := (.leaf ⟨((-7955, -4088, 4484),
    (4360, 1291, 8912), (-4220, 9040, 755)), 2, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0298 : BasePool := (.node gPool8p56_pool56_part_0296
    gPool8p56_pool56_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0299 : BasePool := (.node gPool8p56_pool56_part_0295
    gPool8p56_pool56_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0300 : BasePool := (.node gPool8p56_pool56_part_0292
    gPool8p56_pool56_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0301 : BasePool := (.leaf ⟨((245,
    5840, -8120), (-2000, 7987, 5684), (9800, 1484, 1363)), 2, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0302 : BasePool := (.leaf ⟨((-3205, 8324,
    -4532), (-7220, 955, 6860), (6140, 5468, 5701)), 2, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0303 : BasePool := (.node gPool8p56_pool56_part_0301
    gPool8p56_pool56_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0304 : BasePool := (.leaf ⟨((2995, 1420,
    9440), (3700, -9293, 224), (8800, 3424, -3307)), 2, 6, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0305 : BasePool := (.leaf ⟨((-6005, -200, 8000),
    (6280, -6317, 4556), (4960, 7756, 3917)), 2, 6, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0306 : BasePool := (.node gPool8p56_pool56_part_0304
    gPool8p56_pool56_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0307 : BasePool := (.node gPool8p56_pool56_part_0303
    gPool8p56_pool56_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0308 : BasePool := (.leaf ⟨((595, 4760,
    -8780), (2312, 8491, 4760), (9716, -2312, -595)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0309 : BasePool := (.leaf ⟨((-6853, -1004, 7220),
    (7004, -3653, 6140), (2020, 9260, 3205)), 3, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0310 : BasePool := (.node gPool8p56_pool56_part_0308
    gPool8p56_pool56_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0311 : BasePool := (.leaf ⟨((-4915, -7220, 4880),
    (-4148, -2989, -8600), (7664, -6248, -1525)), 3, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0312 : BasePool := (.leaf ⟨((4309, -2488, 8680),
    (6040, -6355, -4820), (6712, 7316, -1235)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0313 : BasePool := (.node gPool8p56_pool56_part_0311
    gPool8p56_pool56_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0314 : BasePool := (.node gPool8p56_pool56_part_0310
    gPool8p56_pool56_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0315 : BasePool := (.node gPool8p56_pool56_part_0307
    gPool8p56_pool56_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0316 : BasePool := (.node gPool8p56_pool56_part_0300
    gPool8p56_pool56_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0317 : BasePool := (.node gPool8p56_pool56_part_0285
    gPool8p56_pool56_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0318 : BasePool := (.leaf ⟨((8243, -1280, -5524), (-4480,
    -7445, -4960), (-3476, 6560, -6707)), 3, 3, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0319 : BasePool := (.leaf ⟨((2059, -2320, -9512), (-1712,
    9485, -2684), (9640, 2180, 1555)), 3, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0320 : BasePool := (.node gPool8p56_pool56_part_0318
    gPool8p56_pool56_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0321 : BasePool := (.leaf ⟨((4027, 2660, 8764), (9100,
    -2245, -3500), (1036, 9380, -3323)), 3, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0322 : BasePool := (.leaf ⟨((827, 2020, 9764), (-9580,
    -2555, 1340), (2764, -9460, 1723)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0323 : BasePool := (.node gPool8p56_pool56_part_0321
    gPool8p56_pool56_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0324 : BasePool := (.node gPool8p56_pool56_part_0320
    gPool8p56_pool56_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0325 : BasePool := (.leaf ⟨((-493, 580, -9976), (-8260,
    -5645, 80), (-5624, 8240, 757)), 3, 3, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0326 : BasePool := (.leaf ⟨((-6805, 5680, 4640), (-2864,
    -7885, 5452), (6752, 2380, 6989)), 3, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0327 : BasePool := (.node gPool8p56_pool56_part_0325
    gPool8p56_pool56_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0328 : BasePool := (.leaf ⟨((-4717, -7160, 5156), (4040,
    3445, 8480), (-7844, 6080, 1267)), 3, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0329 : BasePool := (.leaf ⟨((3731, 1180, -9208), (-1508,
    -9715, -1856), (-9160, 2080, -3445)), 3, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0330 : BasePool := (.node gPool8p56_pool56_part_0328
    gPool8p56_pool56_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0331 : BasePool := (.node gPool8p56_pool56_part_0327
    gPool8p56_pool56_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0332 : BasePool := (.node gPool8p56_pool56_part_0324
    gPool8p56_pool56_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0333 : BasePool := (.leaf ⟨((-6451, -1100, 7568), (-4532,
    8525, -2624), (-6160, -5120,
    -5995)), 3, 3, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0334 : BasePool := (.leaf ⟨((3829, 1928, 9040), (-6920,
    7085, 1420), (-6128, -6796,
    4045)), 3, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0335 : BasePool := (.node gPool8p56_pool56_part_0333
    gPool8p56_pool56_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0336 : BasePool := (.leaf ⟨((4795, 7340, -4820), (7108,
    -6469, -2780), (-5156,
    -2092, -8315)), 3, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0337 : BasePool := (.leaf ⟨((-757, -5624, 8240), (9976,
    -493, 580), (80, 8260,
    5645)), 3, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0338 : BasePool := (.node gPool8p56_pool56_part_0336
    gPool8p56_pool56_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0339 : BasePool := (.node gPool8p56_pool56_part_0335
    gPool8p56_pool56_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0340 : BasePool := (.leaf ⟨((811, 2552, 9640), (8600,
    -5075,
    620), (5048,
    8236, -2605)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0341 : BasePool := (.leaf ⟨((5555, -140, -8320), (-1268,
    -9901, -680), (-8224, 1432,
    -5515)), 3, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0342 : BasePool := (.node gPool8p56_pool56_part_0340
    gPool8p56_pool56_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0343 : BasePool := (.leaf ⟨((8819, 2608, -3940), (400,
    -8725, -4880), (-4708,
    4144, -7795)), 3, 4, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0344 : BasePool := (.leaf ⟨((5755, -6700, -4700), (-3620,
    -7237, 5884), (-7340,
    -1684, -6587)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0345 : BasePool := (.node gPool8p56_pool56_part_0343
    gPool8p56_pool56_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0346 : BasePool := (.node gPool8p56_pool56_part_0342
    gPool8p56_pool56_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0347 : BasePool := (.node gPool8p56_pool56_part_0339
    gPool8p56_pool56_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0348 : BasePool := (.node gPool8p56_pool56_part_0332
    gPool8p56_pool56_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0349 : BasePool := (.leaf ⟨((-2605, 4360, -8620),
    (-6920, 5387, 4816), (6740, 7216, 1613)), 3, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0350 : BasePool := (.leaf ⟨((6125, -1412, 7784), (-700,
    9709, 2312), (-7880, -1960, 5845)), 3, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0351 : BasePool := (.node gPool8p56_pool56_part_0349
    gPool8p56_pool56_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0352 : BasePool := (.leaf ⟨((-9005, 20, 4360), (-3500,
    5933, -7256), (-2600, -8056, -5333)), 3, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0353 : BasePool := (.leaf ⟨((-2765, 2132, 9376), (4820,
    8749,
    -568), (-8320, 4360, -3445)), 3, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0354 : BasePool := (.node gPool8p56_pool56_part_0352
    gPool8p56_pool56_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0355 : BasePool := (.node gPool8p56_pool56_part_0351
    gPool8p56_pool56_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0356 : BasePool := (.leaf ⟨((-5075, -8488, 1516),
    (5800, -2059, 7888), (-6380, 4880, 5965)), 3, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0357 : BasePool := (.leaf ⟨((-3115, 2104, 9272), (-9320,
    -2605, -2540), (1880, -9428, 2771)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0358 : BasePool := (.node gPool8p56_pool56_part_0356
    gPool8p56_pool56_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0359 : BasePool := (.leaf ⟨((-725, 8744, -4808),
    (-8120, 2285, 5380), (5800, 4292, 6931)), 3, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0360 : BasePool := (.leaf ⟨((-3475, 7384, -5788), (8120,
    -725, -5800), (-4700, -6712, -5741)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0361 : BasePool := (.node gPool8p56_pool56_part_0359
    gPool8p56_pool56_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0362 : BasePool := (.node gPool8p56_pool56_part_0358
    gPool8p56_pool56_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0363 : BasePool := (.node gPool8p56_pool56_part_0355
    gPool8p56_pool56_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0364 : BasePool := (.leaf ⟨((2165,
    1624, 9632), (8680, 4205, -2660), (-4480, 8932, -499)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0365 : BasePool := (.leaf ⟨((-5485, -8072,
    2204), (8120, -5771, -928), (2020, 1280, 9715)), 3, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0366 : BasePool := (.node gPool8p56_pool56_part_0364
    gPool8p56_pool56_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0367 : BasePool := (.leaf ⟨((4915, -2848,
    8236), (1280, 9589, 2552), (-8620, -200, 5075)), 3, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0368 : BasePool := (.leaf ⟨((-2605, -8084, 5288),
    (-8980, 4045, 1760), (-3560, -4288, -8309)), 3, 5, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0369 : BasePool := (.node gPool8p56_pool56_part_0367
    gPool8p56_pool56_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0370 : BasePool := (.node gPool8p56_pool56_part_0366
    gPool8p56_pool56_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0371 : BasePool := (.leaf ⟨((-1675,
    -6776, -7168), (8120, -5075, 2900), (-5600, -5332, 6349)), 3, 5, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0372 : BasePool := (.leaf ⟨((6395, 532,
    7676), (6460, 5051, -5732), (-4180, 8620, 2885)), 3, 5, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0373 : BasePool := (.node gPool8p56_pool56_part_0371
    gPool8p56_pool56_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0374 : BasePool := (.leaf ⟨((5755,
    -6700, -4700), (8060, 3643, 4676), (-1420, -6476, 7493)), 3, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0375 : BasePool := (.leaf ⟨((-4165, 724,
    9068), (-9020, 965, -4220), (-1180, -9932, 251)), 3, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0376 : BasePool := (.node gPool8p56_pool56_part_0374
    gPool8p56_pool56_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0377 : BasePool := (.node gPool8p56_pool56_part_0373
    gPool8p56_pool56_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0378 : BasePool := (.node gPool8p56_pool56_part_0370
    gPool8p56_pool56_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0379 : BasePool := (.node gPool8p56_pool56_part_0363
    gPool8p56_pool56_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0380 : BasePool := (.node gPool8p56_pool56_part_0348
    gPool8p56_pool56_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0381 : BasePool := (.node gPool8p56_pool56_part_0317
    gPool8p56_pool56_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0382 : BasePool := (.leaf ⟨((6805, -3280, -6560), (-3280,
    6643, -6724), (6560, 6724, 3443)),
    3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0383 : BasePool := (.leaf ⟨((595, 7028, 7096), (4940,
    5971,
    -6328), (-8680, 3880, -3115)), 3, 6, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0384 : BasePool := (.node gPool8p56_pool56_part_0382
    gPool8p56_pool56_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0385 : BasePool := (.leaf ⟨((1925, -4076, -8932), (9380,
    -1925, 2900), (-2900, -8932, 3451)), 3, 6,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0386 : BasePool := (.leaf ⟨((-4525, 1912, -8716), (8600,
    3541, -3688), (2380, -9160, -3245)), 3, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0387 : BasePool := (.node gPool8p56_pool56_part_0385
    gPool8p56_pool56_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0388 : BasePool := (.node gPool8p56_pool56_part_0384
    gPool8p56_pool56_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0389 : BasePool := (.leaf ⟨((2995, -8800, 3700), (9440,
    3307, 224), (-1420, 3424, 9293)), 3,
    6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0390 : BasePool := (.leaf ⟨((-5755, 3700, -7300), (-260,
    8837, 4684), (8180, 2884, -4987)), 3, 6, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0391 : BasePool := (.node gPool8p56_pool56_part_0389
    gPool8p56_pool56_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0392 : BasePool := (.leaf ⟨((2245, 3500, 9100), (9380,
    -3323, -1036), (2660, 8764, -4027)), 3, 6,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0393 : BasePool := (.leaf ⟨((-4883, 956, -8680), (8644,
    -883, -4960), (-1240, -9920, -395)), 4, 1, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0394 : BasePool := (.node gPool8p56_pool56_part_0392
    gPool8p56_pool56_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0395 : BasePool := (.node gPool8p56_pool56_part_0391
    gPool8p56_pool56_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0396 : BasePool := (.node gPool8p56_pool56_part_0388
    gPool8p56_pool56_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0397 : BasePool := (.leaf ⟨((3781, 2108, 9020), (-2540,
    9605, -1180), (-8908, -1844,
    4165)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0398 : BasePool := (.leaf ⟨((1427, -7064, 6940), (-8536,
    2677, 4480), (-5020, -6560,
    -5645)), 4, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0399 : BasePool := (.node gPool8p56_pool56_part_0397
    gPool8p56_pool56_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0400 : BasePool := (.leaf ⟨((7379, 6472, -1940), (3160,
    -5845, -7480), (-5972,
    4904, -6355)), 4, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0401 : BasePool := (.leaf ⟨((8819, 892, -4640), (2180,
    -9485, 2320), (-4192, -3056,
    -8555)), 4, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0402 : BasePool := (.node gPool8p56_pool56_part_0400
    gPool8p56_pool56_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0403 : BasePool := (.node gPool8p56_pool56_part_0399
    gPool8p56_pool56_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0404 : BasePool := (.leaf ⟨((-8525, 1100, 5120), (4532,
    6451, 6160),
    (-2624, 7568, -5995)), 4, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0405 : BasePool := (.leaf ⟨((-763, 1516, -9860), (-6884,
    -7237, -580),
    (-7220, 6740, 1595)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0406 : BasePool := (.node gPool8p56_pool56_part_0404
    gPool8p56_pool56_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0407 : BasePool := (.leaf ⟨((-1363, -5684, -8120), (9716,
    -2387, 40),
    (-1960, -7880, 5845)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0408 : BasePool := (.leaf ⟨((-725, 1400, -9880), (9512,
    3091, -260), (3016,
    -9412, -1555)), 4, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0409 : BasePool := (.node gPool8p56_pool56_part_0407
    gPool8p56_pool56_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0410 : BasePool := (.node gPool8p56_pool56_part_0406
    gPool8p56_pool56_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0411 : BasePool := (.node gPool8p56_pool56_part_0403
    gPool8p56_pool56_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0412 : BasePool := (.node gPool8p56_pool56_part_0396
    gPool8p56_pool56_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0413 : BasePool := (.leaf ⟨((-6451, -1100, -7568),
    (-4532, 8525, 2624), (6160, 5120, -5995)), 4, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0414 : BasePool := (.leaf ⟨((9461, -2960, -1352),
    (-3248, -8845, -3364), (-200, 3620, -9325)), 4, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0415 : BasePool := (.node gPool8p56_pool56_part_0413
    gPool8p56_pool56_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0416 : BasePool := (.leaf ⟨((-9395, -2320,
    2540), (-944, -5365, -8392), (3308, -8120, 4819)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0417 : BasePool := (.leaf ⟨((6227, 2740, 7336),
    (3380, -9395, 640), (7064, 2080, -6773)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0418 : BasePool := (.node gPool8p56_pool56_part_0416
    gPool8p56_pool56_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0419 : BasePool := (.node gPool8p56_pool56_part_0415
    gPool8p56_pool56_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0420 : BasePool := (.leaf ⟨((-7685,
    4820, 4220), (3364, 8645, -3748), (-5452, -1460, -8261)), 4, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0421 : BasePool := (.leaf ⟨((-8173,
    -5720, -764), (5320, -6955, -4840), (2236, -4360, 8723)), 4, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0422 : BasePool := (.node gPool8p56_pool56_part_0420
    gPool8p56_pool56_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0423 : BasePool := (.leaf ⟨((3949, -2020, -8968), (7132,
    -5485, 4376), (-5800, -8120, -725)), 4, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0424 : BasePool := (.leaf ⟨((301, -5320, 8468), (9368,
    3115,
    1624), (-3500, 7880, 5075)), 4, 2, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0425 : BasePool := (.node gPool8p56_pool56_part_0423
    gPool8p56_pool56_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0426 : BasePool := (.node gPool8p56_pool56_part_0422
    gPool8p56_pool56_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0427 : BasePool := (.node gPool8p56_pool56_part_0419
    gPool8p56_pool56_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0428 : BasePool := (.leaf ⟨((-59, 8540, -5212), (-3788,
    4805, 7916), (9260, 2020, 3205)), 4, 2, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0429 : BasePool := (.leaf ⟨((3221, -8240, 4672), (-4528,
    2995, 8404), (-8320, -4820, -2765)), 4, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0430 : BasePool := (.node gPool8p56_pool56_part_0428
    gPool8p56_pool56_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0431 : BasePool := (.leaf ⟨((-1453, 9100, -3896), (3380,
    -3245, -8840), (-9304, -2600, -2603)), 4, 3, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0432 : BasePool := (.leaf ⟨((133, 980, 9956), (-2660,
    -9595,
    980), (9644, -2660, 133)), 4, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0433 : BasePool := (.node gPool8p56_pool56_part_0431
    gPool8p56_pool56_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0434 : BasePool := (.node gPool8p56_pool56_part_0430
    gPool8p56_pool56_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0435 : BasePool := (.leaf ⟨((-6349, -80, 7732), (2768,
    -9365, 2176), (7220, 3520, 5965)), 4, 3, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0436 : BasePool := (.leaf ⟨((-3947, 2960, -8704), (-2320,
    8845, 4060), (8896, 3620, -2803)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0437 : BasePool := (.node gPool8p56_pool56_part_0435
    gPool8p56_pool56_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0438 : BasePool := (.leaf ⟨((3443, 580, 9376), (-4540,
    8845,
    1120), (-8224, -4640, 3307)), 4, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0439 : BasePool := (.leaf ⟨((-8429, 440, 5372), (328,
    9995,
    -304), (-5380, -80, -8435)), 4, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0440 : BasePool := (.node gPool8p56_pool56_part_0438
    gPool8p56_pool56_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0441 : BasePool := (.node gPool8p56_pool56_part_0437
    gPool8p56_pool56_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0442 : BasePool := (.node gPool8p56_pool56_part_0434
    gPool8p56_pool56_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0443 : BasePool := (.node gPool8p56_pool56_part_0427
    gPool8p56_pool56_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0444 : BasePool := (.node gPool8p56_pool56_part_0412
    gPool8p56_pool56_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0445 : BasePool := (.leaf ⟨((2125, -5620, 8000), (9716,
    2125, -1088), (-1088,
    8000, 5909)), 4, 3, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0446 : BasePool := (.leaf ⟨((3475, 9380, 200), (-9316,
    3475,
    -1112), (-1112, 200,
    9941)), 4, 3, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0447 : BasePool := (.node gPool8p56_pool56_part_0445
    gPool8p56_pool56_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0448 : BasePool := (.leaf ⟨((-595, -4940, 8680), (7028,
    5971, 3880), (-7096, 6328,
    3115)), 4, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0449 : BasePool := (.leaf ⟨((2675, -6500, 7120), (-9628,
    -1421, 2320), (-496, -7472,
    -6635)), 4, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0450 : BasePool := (.node gPool8p56_pool56_part_0448
    gPool8p56_pool56_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0451 : BasePool := (.node gPool8p56_pool56_part_0447
    gPool8p56_pool56_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0452 : BasePool := (.leaf ⟨((6917, -356, -7220), (-3244,
    -9083, -2660),
    (-6460, 4180, -6395)), 4, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0453 : BasePool := (.leaf ⟨((6157, -2176, 7580), (-7424,
    -4843, 4640),
    (2660, -8480, -4595)), 4, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0454 : BasePool := (.node gPool8p56_pool56_part_0452
    gPool8p56_pool56_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0455 : BasePool := (.leaf ⟨((-4651, 568, -8840), (-8680,
    -2285,
    4420), (-1768, 9724, 1555)), 4, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0456 : BasePool := (.leaf ⟨((-1453, 9304, -3380), (3896,
    -2603,
    -8840), (-9100, -2600, -3245)), 4, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0457 : BasePool := (.node gPool8p56_pool56_part_0455
    gPool8p56_pool56_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0458 : BasePool := (.node gPool8p56_pool56_part_0454
    gPool8p56_pool56_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0459 : BasePool := (.node gPool8p56_pool56_part_0451
    gPool8p56_pool56_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0460 : BasePool := (.leaf ⟨((4525, -3700,
    8120), (5452, -6061, -5800), (7064, 7048, -725)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0461 : BasePool := (.leaf ⟨((755, 1060, -9920),
    (7132, 6899, 1280), (6976, -7168, -235)), 4, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0462 : BasePool := (.node gPool8p56_pool56_part_0460
    gPool8p56_pool56_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0463 : BasePool := (.leaf ⟨((-1043, -6076, 7880),
    (1724, 7693, 6160), (-9800, 2000, 245)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0464 : BasePool := (.leaf ⟨((5675, -1400, -8120), (5992,
    7469, 2900), (5656, -6508, 5075)), 4, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0465 : BasePool := (.node gPool8p56_pool56_part_0463
    gPool8p56_pool56_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0466 : BasePool := (.node gPool8p56_pool56_part_0462
    gPool8p56_pool56_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0467 : BasePool := (.leaf ⟨((5075, 5800, -6380),
    (-1928, 7979, 5720), (8404, -1672, 5165)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0468 : BasePool := (.leaf ⟨((1019, -4292, 8980), (-4820,
    7685, 4220), (-8708, -4756, -1285)), 4, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0469 : BasePool := (.node gPool8p56_pool56_part_0467
    gPool8p56_pool56_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0470 : BasePool := (.leaf ⟨((2125, -304, -9772),
    (-7120, 6805, -1760), (6700, 7328, 1229)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0471 : BasePool := (.leaf ⟨((-755, 4700, -8800), (-9820,
    -1907, -176), (-1760, 8624, 4757)), 4, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0472 : BasePool := (.node gPool8p56_pool56_part_0470
    gPool8p56_pool56_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0473 : BasePool := (.node gPool8p56_pool56_part_0469
    gPool8p56_pool56_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0474 : BasePool := (.node gPool8p56_pool56_part_0466
    gPool8p56_pool56_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0475 : BasePool := (.node gPool8p56_pool56_part_0459
    gPool8p56_pool56_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0476 : BasePool := (.leaf ⟨((-9395, -2320, 2540), (-3440,
    6293, -6976), (20, -7424, -6707)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0477 : BasePool := (.leaf ⟨((-5435, -8236, 1652), (-580,
    -1595, -9860), (8380, -5452, 389)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0478 : BasePool := (.node gPool8p56_pool56_part_0476
    gPool8p56_pool56_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0479 : BasePool := (.leaf ⟨((-3245, 6860, -6520), (5900,
    -3923, -7064), (-7400, -6136, -2773)), 4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0480 : BasePool := (.leaf ⟨((5755, 4700, -6700), (7340,
    -6587, 1684), (-3620, -5884, -7237)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0481 : BasePool := (.node gPool8p56_pool56_part_0479
    gPool8p56_pool56_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0482 : BasePool := (.node gPool8p56_pool56_part_0478
    gPool8p56_pool56_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0483 : BasePool := (.leaf ⟨((7675, -3268, -5524), (3500,
    9349, -668), (5380, -1420, 8315)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0484 : BasePool := (.leaf ⟨((-5485, -4376, 7132), (8120,
    -725, 5800), (-2020, 8968, 3949)), 4, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0485 : BasePool := (.node gPool8p56_pool56_part_0483
    gPool8p56_pool56_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0486 : BasePool := (.leaf ⟨((8525, 2764, -4448), (3380,
    -9395, 640), (-4000, -2048, -8939)), 4, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0487 : BasePool := (.leaf ⟨((-1555, -836, -9848), (-9020,
    -3955, 1760), (-4040, 9152, -139)), 4, 5, 21,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0488 : BasePool := (.node gPool8p56_pool56_part_0486
    gPool8p56_pool56_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0489 : BasePool := (.node gPool8p56_pool56_part_0485
    gPool8p56_pool56_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0490 : BasePool := (.node gPool8p56_pool56_part_0482
    gPool8p56_pool56_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0491 : BasePool := (.leaf ⟨((5075, -812, 8584), (3500,
    -8909, -2912), (7880, 4480,
    -4235)), 4, 5, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0492 : BasePool := (.leaf ⟨((2995, 1280, -9460), (8800,
    -4213, 2216), (-3700, -8984,
    -2387)), 4, 5, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0493 : BasePool := (.node gPool8p56_pool56_part_0491
    gPool8p56_pool56_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0494 : BasePool := (.leaf ⟨((6355, -4360, 6380), (7480,
    1397, -6496), (1940, 8896,
    4147)), 4, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0495 : BasePool := (.leaf ⟨((4795, 2324, 8468), (-2980,
    -8645, 4060), (8260, -4468, -3451)),
    4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0496 : BasePool := (.node gPool8p56_pool56_part_0494
    gPool8p56_pool56_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0497 : BasePool := (.node gPool8p56_pool56_part_0493
    gPool8p56_pool56_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0498 : BasePool := (.leaf ⟨((-1595, 7220, 6740), (9860,
    763,
    1516), (580, 6884,
    -7237)), 4, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0499 : BasePool := (.leaf ⟨((2165, 1624, -9632), (8680,
    4205, 2660), (4480, -8932, -499)),
    4, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0500 : BasePool := (.node gPool8p56_pool56_part_0498
    gPool8p56_pool56_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0501 : BasePool := (.leaf ⟨((4165, 1724, -8932), (2380,
    9275, 2900), (8780, -3332, 3451)),
    4, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0502 : BasePool := (.leaf ⟨((-365, -7396, 6728), (7580,
    -4595, -4640), (6520, 4928, 5771)), 4, 6,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0503 : BasePool := (.node gPool8p56_pool56_part_0501
    gPool8p56_pool56_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0504 : BasePool := (.node gPool8p56_pool56_part_0500
    gPool8p56_pool56_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0505 : BasePool := (.node gPool8p56_pool56_part_0497
    gPool8p56_pool56_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0506 : BasePool := (.node gPool8p56_pool56_part_0490
    gPool8p56_pool56_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0507 : BasePool := (.node gPool8p56_pool56_part_0475
    gPool8p56_pool56_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0508 : BasePool := (.node gPool8p56_pool56_part_0444
    gPool8p56_pool56_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0509 : BasePool := (.node gPool8p56_pool56_part_0381
    gPool8p56_pool56_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p56_pool56_part_0510 : BasePool := (.node gPool8p56_pool56_part_0254
    gPool8p56_pool56_part_0509)

/-- Generated certificate root. -/
noncomputable def pool56 : BasePool := gPool8p56_pool56_part_0510

theorem pool56_ok : poolValid 23 29 dirs23 dirs29 pool56 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
