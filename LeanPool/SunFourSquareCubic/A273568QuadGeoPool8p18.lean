/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool8p18 case. -/
noncomputable abbrev gPool8p18_pool18Part0000 : BasePool := (.leaf ⟨((7641, -5790, 2862), (-2010,
    -6345, -7470), (6138, 5130, -6009)), 0, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0001 : BasePool := (.leaf ⟨((-8841, 450, -4662), (2790,
    8505,
    -4470), (3762, -5250, -7641)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0002 : BasePool := (.node gPool8p18_pool18Part0000
    gPool8p18_pool18Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0003 : BasePool := (.leaf ⟨((-3609, -1770, 9162), (9330,
    -855, 3510), (162, 9810, 1959)), 0, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0004 : BasePool := (.leaf ⟨((-8841, -450, -4662), (-2790,
    8505,
    4470), (3762, 5250, -7641)), 0, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0005 : BasePool := (.node gPool8p18_pool18Part0003
    gPool8p18_pool18Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0006 : BasePool := (.node gPool8p18_pool18Part0002
    gPool8p18_pool18Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0007 : BasePool := (.leaf ⟨((5415, -3870, -7470),
    (342, -8775, 4794), (-8406, -2850, -4617)), 0, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0008 : BasePool := (.leaf ⟨((-2871, 8250, 4878),
    (-9570, -2745, -990), (522, -4950, 8679)), 0, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0009 : BasePool := (.node gPool8p18_pool18Part0007
    gPool8p18_pool18Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0010 : BasePool := (.leaf ⟨((-8793, -4050,
    -2526), (-1674, 7575, -6318), (4470, -5130, -7335)), 0, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0011 : BasePool := (.leaf ⟨((6009, -7470,
    -2862), (-5130, -6345, 5790), (-6138, -2010, -7641)), 0, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0012 : BasePool := (.node gPool8p18_pool18Part0010
    gPool8p18_pool18Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0013 : BasePool := (.node gPool8p18_pool18Part0009
    gPool8p18_pool18Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0014 : BasePool := (.node gPool8p18_pool18Part0006
    gPool8p18_pool18Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0015 : BasePool := (.leaf ⟨((3417, -8910, -3006), (9306,
    2745, 2442), (-1350, -3630, 9225)), 0, 3, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0016 : BasePool := (.leaf ⟨((-7641, 4470, -4662), (5250,
    8505, -450), (3762, -2790, -8841)), 0, 3, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0017 : BasePool := (.node gPool8p18_pool18Part0015
    gPool8p18_pool18Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0018 : BasePool := (.leaf ⟨((-3465, 9270, 1470), (9342,
    3255, 1494), (906, 1890, -9783)), 0, 3, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0019 : BasePool := (.leaf ⟨((2295, -9330, 2790), (2202,
    -2295, -9486), (9486, 2790, 1527)), 0, 3, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0020 : BasePool := (.node gPool8p18_pool18Part0018
    gPool8p18_pool18Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0021 : BasePool := (.node gPool8p18_pool18Part0017
    gPool8p18_pool18Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0022 : BasePool := (.leaf ⟨((-873, 9870, -1386), (9786,
    585,
    -1998), (-1890, -1530, -9705)), 0, 3,
    24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0023 : BasePool := (.leaf ⟨((-6615, 6846, -3078), (4470,
    297, -8946), (-6030, -7290, -3255)), 0, 6, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0024 : BasePool := (.node gPool8p18_pool18Part0022
    gPool8p18_pool18Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0025 : BasePool := (.leaf ⟨((5625, -6978, -4446), (6630,
    585, 7470), (-4950, -7146, 4953)), 0, 6, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0026 : BasePool := (.leaf ⟨((-1305, 7302, 6714), (-9570,
    855, -2790), (-2610, -6786, 6873)), 0, 6, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0027 : BasePool := (.node gPool8p18_pool18Part0025
    gPool8p18_pool18Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0028 : BasePool := (.node gPool8p18_pool18Part0024
    gPool8p18_pool18Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0029 : BasePool := (.node gPool8p18_pool18Part0021
    gPool8p18_pool18Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0030 : BasePool := (.node gPool8p18_pool18Part0014
    gPool8p18_pool18Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0031 : BasePool := (.leaf ⟨((1305, -3714, -9198), (6090,
    7623, -2214),
    (7830, -5310, 3255)), 0, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0032 : BasePool := (.leaf ⟨((-7545, 5058, -4194), (6570,
    5895, -4710), (90,
    -6306, -7767)), 0, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0033 : BasePool := (.node gPool8p18_pool18Part0031
    gPool8p18_pool18Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0034 : BasePool := (.leaf ⟨((8505, -5250, 450), (-4470,
    -7641, -4662),
    (2790, 3762, -8841)), 0, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0035 : BasePool := (.leaf ⟨((3255, -4050, -8550), (9270,
    -441, 3738), (-1890,
    -9138, 3609)), 0, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0036 : BasePool := (.node gPool8p18_pool18Part0034
    gPool8p18_pool18Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0037 : BasePool := (.node gPool8p18_pool18Part0033
    gPool8p18_pool18Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0038 : BasePool := (.leaf ⟨((-7335, -498, -6786), (1770,
    9495,
    -2610), (6570, -3114, -6873)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0039 : BasePool := (.leaf ⟨((2295, -3930, -8910), (5790,
    7911,
    -1998), (7830, -4698, 4089)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0040 : BasePool := (.node gPool8p18_pool18Part0038
    gPool8p18_pool18Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0041 : BasePool := (.leaf ⟨((6345, -7578, 1554), (-4770,
    -5415, -6930), (6090, 3654, -7047)), 0, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0042 : BasePool := (.leaf ⟨((7575, -1674, -6318), (-4050,
    -8793, -2526), (-5130, 4470, -7335)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0043 : BasePool := (.node gPool8p18_pool18Part0041
    gPool8p18_pool18Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0044 : BasePool := (.node gPool8p18_pool18Part0040
    gPool8p18_pool18Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0045 : BasePool := (.node gPool8p18_pool18Part0037
    gPool8p18_pool18Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0046 : BasePool := (.leaf ⟨((6345,
    -7710, 630), (-6090, -5481, -5742), (4770, 3258, -8169)), 0, 6, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0047 : BasePool := (.leaf ⟨((-4455,
    -3630, 8190), (-6090, -5481, -5742), (6570, -7542, 231)), 0, 6, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0048 : BasePool := (.node gPool8p18_pool18Part0046
    gPool8p18_pool18Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0049 : BasePool := (.leaf ⟨((-5145, -3510, 7830), (1890,
    -9369, -2958), (8370, -42, 5481)), 0, 6, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0050 : BasePool := (.leaf ⟨((-6615, 7434, 1038), (6030,
    6087, -5166), (-4470, -2790, -8505)), 0, 6, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0051 : BasePool := (.node gPool8p18_pool18Part0049
    gPool8p18_pool18Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0052 : BasePool := (.node gPool8p18_pool18Part0048
    gPool8p18_pool18Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0053 : BasePool := (.leaf ⟨((2745, -8250, -4950), (9570,
    2871, 522), (990, -4878, 8679)), 0, 6, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0054 : BasePool := (.leaf ⟨((9495, -2982, 1026), (1470,
    7065, 6930), (-2790, -6426, 7143)), 0, 6, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0055 : BasePool := (.node gPool8p18_pool18Part0053
    gPool8p18_pool18Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0056 : BasePool := (.leaf ⟨((-2295, 5790, 7830), (-3930,
    -7911, 4698), (8910, -1998, 4089)), 0, 6, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0057 : BasePool := (.leaf ⟨((-9495, 2010, -2430), (2850,
    2169, -9342), (-1350, -9558, -2631)), 0, 6, 23,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0058 : BasePool := (.node gPool8p18_pool18Part0056
    gPool8p18_pool18Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0059 : BasePool := (.node gPool8p18_pool18Part0055
    gPool8p18_pool18Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0060 : BasePool := (.node gPool8p18_pool18Part0052
    gPool8p18_pool18Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0061 : BasePool := (.node gPool8p18_pool18Part0045
    gPool8p18_pool18Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0062 : BasePool := (.node gPool8p18_pool18Part0030
    gPool8p18_pool18Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0063 : BasePool := (.leaf ⟨((6615, -2142, -7194), (-6570,
    2985,
    -6930), (3630, 9306, 567)), 0, 6, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0064 : BasePool := (.leaf ⟨((-1305, 6090, 7830), (-1470,
    -7929, 5922),
    (9810, -378, 1929)), 0, 6, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0065 : BasePool := (.node gPool8p18_pool18Part0063
    gPool8p18_pool18Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0066 : BasePool := (.leaf ⟨((6615, -6570, -3630), (4470,
    7335,
    -5130), (6030, 1770, 7785)), 0, 0, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0067 : BasePool := (.leaf ⟨((-5645, 8260, 80), (-6940,
    -4795, 5380),
    (4480, 2980, 8435)), 2, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0068 : BasePool := (.node gPool8p18_pool18Part0066
    gPool8p18_pool18Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0069 : BasePool := (.node gPool8p18_pool18Part0065
    gPool8p18_pool18Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0070 : BasePool := (.leaf ⟨((-5125, 3380, 7900), (1900,
    -8525,
    4880), (8380, 4000, 3725)), 2, 0, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0071 : BasePool := (.leaf ⟨((2605, -1240, -9580), (-4360,
    -9005, -20),
    (-8620, 4180, -2885)), 4, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0072 : BasePool := (.node gPool8p18_pool18Part0070
    gPool8p18_pool18Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0073 : BasePool := (.leaf ⟨((-7623, -3714, 5310), (6090,
    -1305,
    7830), (-2214, 9198, 3255)), 0, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0074 : BasePool := (.leaf ⟨((-855, 9810, -1770), (-7974,
    393, 6030),
    (5982, 1926, 7785)), 0, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0075 : BasePool := (.node gPool8p18_pool18Part0073
    gPool8p18_pool18Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0076 : BasePool := (.node gPool8p18_pool18Part0072
    gPool8p18_pool18Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0077 : BasePool := (.node gPool8p18_pool18Part0069
    gPool8p18_pool18Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0078 : BasePool := (.leaf ⟨((5481, -7542, 3630),
    (-5742, -231, 8190), (-6090, -6570, -4455)), 0, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0079 : BasePool := (.leaf ⟨((7047, 6090, -3654),
    (-1554, 6345, 7578), (6930, -4770, 5415)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0080 : BasePool := (.node gPool8p18_pool18Part0078
    gPool8p18_pool18Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0081 : BasePool := (.leaf ⟨((7545, 6570, -90),
    (-5058, 5895, 6306), (4194, -4710, 7767)), 0, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0082 : BasePool := (.leaf ⟨((1065, 7470, 6570), (4122,
    -6345, 6546), (9054, 2010, -3753)), 0, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0083 : BasePool := (.node gPool8p18_pool18Part0081
    gPool8p18_pool18Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0084 : BasePool := (.node gPool8p18_pool18Part0080
    gPool8p18_pool18Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0085 : BasePool := (.leaf ⟨((6009, 5130,
    -6138), (7470, -6345, 2010), (-2862, -5790, -7641)), 0, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0086 : BasePool := (.leaf ⟨((7977, -1350,
    5886), (-3186, -9225, 2202), (5130, -3630, -7785)), 0, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0087 : BasePool := (.node gPool8p18_pool18Part0085
    gPool8p18_pool18Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0088 : BasePool := (.leaf ⟨((-5193,
    3870, 7626), (7974, 5415, 2682), (-3090, 7470, -5895)), 0, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0089 : BasePool := (.leaf ⟨((4455, -8730,
    -2010), (-1602, -2985, 9414), (-8814, -3870, -2727)), 0, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0090 : BasePool := (.node gPool8p18_pool18Part0088
    gPool8p18_pool18Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0091 : BasePool := (.node gPool8p18_pool18Part0087
    gPool8p18_pool18Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0092 : BasePool := (.node gPool8p18_pool18Part0084
    gPool8p18_pool18Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0093 : BasePool := (.node gPool8p18_pool18Part0077
    gPool8p18_pool18Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0094 : BasePool := (.leaf ⟨((-7623, 5310, -3714), (-2214,
    3255, 9198), (6090, 7830, -1305)), 0, 2, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0095 : BasePool := (.leaf ⟨((9657, 1770, -1926), (-174,
    7785, 6282), (2610, -6030, 7545)), 0, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0096 : BasePool := (.node gPool8p18_pool18Part0094
    gPool8p18_pool18Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0097 : BasePool := (.leaf ⟨((-9225, 3630, -1350), (2442,
    2745, -9306), (-3006, -8910, -3417)), 0, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0098 : BasePool := (.leaf ⟨((-7545, -1530, -6390), (5202,
    -7335, -4386), (-4014, -6630, 6327)), 0, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0099 : BasePool := (.node gPool8p18_pool18Part0097
    gPool8p18_pool18Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0100 : BasePool := (.node gPool8p18_pool18Part0096
    gPool8p18_pool18Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0101 : BasePool := (.leaf ⟨((-4455, -6090, 6570), (3630,
    5481, 7542), (-8190, 5742, -231)), 0, 6,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0102 : BasePool := (.leaf ⟨((-825, -1026, 9918), (8550,
    -5193, 174), (5130, 8490, 1305)), 0, 6, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0103 : BasePool := (.node gPool8p18_pool18Part0101
    gPool8p18_pool18Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0104 : BasePool := (.leaf ⟨((8917, 3256, -3160), (-1256,
    8467, 5180), (4360, -4220, 7955)), 2, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0105 : BasePool := (.leaf ⟨((9205, -560, -3880), (-3568,
    -5299, -7700), (-1624, 8468, -5075)), 2, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0106 : BasePool := (.node gPool8p18_pool18Part0104
    gPool8p18_pool18Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0107 : BasePool := (.node gPool8p18_pool18Part0103
    gPool8p18_pool18Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0108 : BasePool := (.node gPool8p18_pool18Part0100
    gPool8p18_pool18Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0109 : BasePool := (.leaf ⟨((-8315, -4820, 2780), (-3452,
    8389, 4220), (-4364, 2548,
    -8635)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0110 : BasePool := (.leaf ⟨((-9605, -1940, -2020),
    (-2428,
    2171, 9460), (-1396, 9572,
    -2555)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0111 : BasePool := (.node gPool8p18_pool18Part0109
    gPool8p18_pool18Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0112 : BasePool := (.leaf ⟨((-7237, 6884, 580), (-1516,
    -763, -9860), (-6740,
    -7220, 1595)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0113 : BasePool := (.leaf ⟨((-9845, 1240, 1280), (1768,
    7699, 6140), (-224, 6268,
    -7795)), 2, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0114 : BasePool := (.node gPool8p18_pool18Part0112
    gPool8p18_pool18Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0115 : BasePool := (.node gPool8p18_pool18Part0111
    gPool8p18_pool18Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0116 : BasePool := (.leaf ⟨((-6061, 2552, 7540), (440,
    -9355, 3520), (7948,
    2464, 5555)), 2, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0117 : BasePool := (.leaf ⟨((8149, 3832, -4360), (-5800,
    5075, -6380), (-232, 7724,
    6355)), 2, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0118 : BasePool := (.node gPool8p18_pool18Part0116
    gPool8p18_pool18Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0119 : BasePool := (.leaf ⟨((3643, -6476, -6700), (-4676,
    -7493, 4700), (-8060,
    1420, -5755)), 2, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0120 : BasePool := (.leaf ⟨((2699, -5368, -8000), (200,
    -8275, 5620), (-9632, -1676,
    -2125)), 2, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0121 : BasePool := (.node gPool8p18_pool18Part0119
    gPool8p18_pool18Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0122 : BasePool := (.node gPool8p18_pool18Part0118
    gPool8p18_pool18Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0123 : BasePool := (.node gPool8p18_pool18Part0115
    gPool8p18_pool18Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0124 : BasePool := (.node gPool8p18_pool18Part0108
    gPool8p18_pool18Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0125 : BasePool := (.node gPool8p18_pool18Part0093
    gPool8p18_pool18Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0126 : BasePool := (.node gPool8p18_pool18Part0062
    gPool8p18_pool18Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0127 : BasePool := (.leaf ⟨((-6955, 7160,
    -680), (-7192, -6931, 580), (-56, 892, 9965)), 2, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0128 : BasePool := (.leaf ⟨((-9101, -2768, -3100),
    (3440, -9205, -1880), (-2332, -2776, 9325)), 2, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0129 : BasePool := (.node gPool8p18_pool18Part0127
    gPool8p18_pool18Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0130 : BasePool := (.leaf ⟨((-4915, 1280,
    8620), (-2848, -9589, -200), (8236, -2552, 5075)), 2, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0131 : BasePool := (.leaf ⟨((7571, -3172,
    -5720), (6500, 2675, 7120), (-728, -9104, 4085)), 2, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0132 : BasePool := (.node gPool8p18_pool18Part0130
    gPool8p18_pool18Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0133 : BasePool := (.node gPool8p18_pool18Part0129
    gPool8p18_pool18Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0134 : BasePool := (.leaf ⟨((-3259, 4388, 8380), (-3500,
    7675, -5380), (-8788, -4684, -965)), 2, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0135 : BasePool := (.leaf ⟨((-8909, -2912, 3500), (-4480,
    4235, -7880), (812, -8584, -5075)), 2, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0136 : BasePool := (.node gPool8p18_pool18Part0134
    gPool8p18_pool18Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0137 : BasePool := (.leaf ⟨((-6707, -3476, 6560), (-5524,
    8243, -1280), (-4960, -4480, -7445)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0138 : BasePool := (.leaf ⟨((9395, -2740, 2080), (332,
    -5299, -8480), (3424, 8032, -4885)), 2, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0139 : BasePool := (.node gPool8p18_pool18Part0137
    gPool8p18_pool18Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0140 : BasePool := (.node gPool8p18_pool18Part0136
    gPool8p18_pool18Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0141 : BasePool := (.node gPool8p18_pool18Part0133
    gPool8p18_pool18Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0142 : BasePool := (.leaf ⟨((8075, -5800, 1120), (-3352,
    -6061, -7220), (4864, 5452,
    -6835)), 2, 1, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0143 : BasePool := (.leaf ⟨((6667, -5744, 4760), (944,
    -5683, -8180), (7400, 5900,
    -3245)), 2, 1, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0144 : BasePool := (.node gPool8p18_pool18Part0142
    gPool8p18_pool18Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0145 : BasePool := (.leaf ⟨((-1613, 8716, 4640), (9716,
    563,
    2320), (1760, 4880,
    -8555)), 2, 1, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0146 : BasePool := (.leaf ⟨((5491, -6212, 5600), (-6460,
    -7405, -1880), (5312, -2584,
    -8075)), 2, 1, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0147 : BasePool := (.node gPool8p18_pool18Part0145
    gPool8p18_pool18Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0148 : BasePool := (.node gPool8p18_pool18Part0144
    gPool8p18_pool18Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0149 : BasePool := (.leaf ⟨((-9965, 580, 680), (892,
    6931,
    7160), (-56,
    7192, -6955)), 2, 1, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0150 : BasePool := (.leaf ⟨((6587, -5884, -4700), (-1684,
    -7237, 6700), (-7340,
    -3620, -5755)), 2, 1, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0151 : BasePool := (.node gPool8p18_pool18Part0149
    gPool8p18_pool18Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0152 : BasePool := (.leaf ⟨((-4997, 7204, 4820), (6796,
    -197, 7340), (5380,
    6940, -4795)), 2, 1, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0153 : BasePool := (.leaf ⟨((9325, -200, 3620), (-1352,
    -9461, 2960), (3364, -3248,
    -8845)), 2, 1, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0154 : BasePool := (.node gPool8p18_pool18Part0152
    gPool8p18_pool18Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0155 : BasePool := (.node gPool8p18_pool18Part0151
    gPool8p18_pool18Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0156 : BasePool := (.node gPool8p18_pool18Part0148
    gPool8p18_pool18Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0157 : BasePool := (.node gPool8p18_pool18Part0141
    gPool8p18_pool18Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0158 : BasePool := (.leaf ⟨((9589, -200, -2848), (2552,
    5075, 8236), (1280, -8620, 4915)), 2, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0159 : BasePool := (.leaf ⟨((-5261, 2080, 8252), (6752,
    -4885,
    5536), (5180, 8480, 1165)), 2, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0160 : BasePool := (.node gPool8p18_pool18Part0158
    gPool8p18_pool18Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0161 : BasePool := (.leaf ⟨((9605, -580, 2740), (1324,
    -7685,
    -6268), (2468, 6380, -7301)), 2, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0162 : BasePool := (.leaf ⟨((-1165, 9920, 580), (-6944,
    -395, -7192),
    (-7108, -1240, 6931)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0163 : BasePool := (.node gPool8p18_pool18Part0161
    gPool8p18_pool18Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0164 : BasePool := (.node gPool8p18_pool18Part0160
    gPool8p18_pool18Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0165 : BasePool := (.leaf ⟨((301, 5320, 8468), (-9368,
    3115,
    -1624), (-3500, -7880, 5075)), 2, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0166 : BasePool := (.leaf ⟨((-6971, -260, 7172), (-5972,
    5755,
    -5596), (-3980, -8180, -4165)), 2, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0167 : BasePool := (.node gPool8p18_pool18Part0165
    gPool8p18_pool18Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0168 : BasePool := (.leaf ⟨((7829, -2080, 5872), (-928,
    -9715, -2204), (6160, 1180, -7795)), 2, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0169 : BasePool := (.leaf ⟨((-4597, 7280, -5096), (-7280,
    205, 6860), (5096, 6860, 5203)), 2, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0170 : BasePool := (.node gPool8p18_pool18Part0168
    gPool8p18_pool18Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0171 : BasePool := (.node gPool8p18_pool18Part0167
    gPool8p18_pool18Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0172 : BasePool := (.node gPool8p18_pool18Part0164
    gPool8p18_pool18Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0173 : BasePool := (.leaf ⟨((-5771,
    -1280, 8072), (-928, -9715, -2204), (8120, -2020, 5485)), 2, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0174 : BasePool := (.leaf ⟨((1477,
    -6380, -7564), (-9860, -1595, -580), (-836, 7540, -6523)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0175 : BasePool := (.node gPool8p18_pool18Part0173
    gPool8p18_pool18Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0176 : BasePool := (.leaf ⟨((-9005, 4180, -1240), (-3476,
    -5165, 7832), (2632, 7480, 6101)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0177 : BasePool := (.leaf ⟨((5645, -580, -8240), (-2236,
    -9715, -848), (-7952, 2320, -5611)), 2, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0178 : BasePool := (.node gPool8p18_pool18Part0176
    gPool8p18_pool18Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0179 : BasePool := (.node gPool8p18_pool18Part0175
    gPool8p18_pool18Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0180 : BasePool := (.leaf ⟨((8525, 4880, 1900), (5104,
    -8555, -928), (1172, 1760, -9779)), 2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0181 : BasePool := (.leaf ⟨((-5515, 6080, -5720), (-5536,
    -7795, -2948), (-6248, 1540, 7661)), 2, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0182 : BasePool := (.node gPool8p18_pool18Part0180
    gPool8p18_pool18Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0183 : BasePool := (.leaf ⟨((2477, -3160, -9164), (3160,
    9205, -2320), (9164, -2320, 3277)), 2, 2, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0184 : BasePool := (.leaf ⟨((9197, 1340, -3704), (580,
    8845,
    4640), (3896, -4480, 8053)), 2, 2, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0185 : BasePool := (.node gPool8p18_pool18Part0183
    gPool8p18_pool18Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0186 : BasePool := (.node gPool8p18_pool18Part0182
    gPool8p18_pool18Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0187 : BasePool := (.node gPool8p18_pool18Part0179
    gPool8p18_pool18Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0188 : BasePool := (.node gPool8p18_pool18Part0172
    gPool8p18_pool18Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0189 : BasePool := (.node gPool8p18_pool18Part0157
    gPool8p18_pool18Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0190 : BasePool := (.leaf ⟨((2675, -7120, -6500), (-496,
    6635, -7472), (9628,
    2320, 1421)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0191 : BasePool := (.leaf ⟨((-9019, 3380, -2708), (1508,
    8315, 5356), (4060, 4420,
    -8005)), 2, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0192 : BasePool := (.node gPool8p18_pool18Part0190
    gPool8p18_pool18Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0193 : BasePool := (.leaf ⟨((-9461, -200, 3248), (-1352,
    9325, -3364), (-2960,
    -3620, -8845)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0194 : BasePool := (.leaf ⟨((-7669, -2320, 5992), (-2192,
    9715, 956), (-6040, -580,
    -7955)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0195 : BasePool := (.node gPool8p18_pool18Part0193
    gPool8p18_pool18Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0196 : BasePool := (.node gPool8p18_pool18Part0192
    gPool8p18_pool18Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0197 : BasePool := (.leaf ⟨((6349, -7220, 2768), (7732,
    5965, -2176), (-80,
    3520, 9365)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0198 : BasePool := (.leaf ⟨((-6133, 5720, -5456), (5720,
    -1555, -8060), (-5456, -8060,
    -2317)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0199 : BasePool := (.node gPool8p18_pool18Part0197
    gPool8p18_pool18Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0200 : BasePool := (.leaf ⟨((3475, -9380, 200), (9316,
    3475,
    1112), (-1112, -200,
    9941)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0201 : BasePool := (.leaf ⟨((6157, 400, -7876), (-6160,
    -5995, -5120), (-4924, 8000,
    -3443)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0202 : BasePool := (.node gPool8p18_pool18Part0200
    gPool8p18_pool18Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0203 : BasePool := (.node gPool8p18_pool18Part0199
    gPool8p18_pool18Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0204 : BasePool := (.node gPool8p18_pool18Part0196
    gPool8p18_pool18Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0205 : BasePool := (.leaf ⟨((8627, 4640, -2036), (4960,
    -8555,
    1520), (-1036, -2320, -9677)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0206 : BasePool := (.leaf ⟨((-6835, 7280, -620), (5104,
    5365, 6728),
    (5228, 4280, -7379)), 2, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0207 : BasePool := (.node gPool8p18_pool18Part0205
    gPool8p18_pool18Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0208 : BasePool := (.leaf ⟨((9677, 1520, -2036), (-2320,
    8555,
    -4640), (1036, 4960, 8627)), 2, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0209 : BasePool := (.leaf ⟨((-9613, 2660, 784), (2660,
    8045,
    5320),
    (784, 5320, -8437)), 2, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0210 : BasePool := (.node gPool8p18_pool18Part0208
    gPool8p18_pool18Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0211 : BasePool := (.node gPool8p18_pool18Part0207
    gPool8p18_pool18Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0212 : BasePool := (.leaf ⟨((-1421, 7780, 6128), (-9628,
    365,
    -2696), (-2320, -6280, 7435)), 2, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0213 : BasePool := (.leaf ⟨((-3083, 3760, 8744), (-6160,
    -7795,
    1180), (7256, -5020, 4717)), 2, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0214 : BasePool := (.node gPool8p18_pool18Part0212
    gPool8p18_pool18Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0215 : BasePool := (.leaf ⟨((5555, -8320, -140), (8224,
    5515,
    -1432), (1268, 680, 9901)), 2, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0216 : BasePool := (.leaf ⟨((3475, -8120, 4700), (7384,
    -725, -6712),
    (5788, 5800, 5741)), 2, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0217 : BasePool := (.node gPool8p18_pool18Part0215
    gPool8p18_pool18Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0218 : BasePool := (.node gPool8p18_pool18Part0214
    gPool8p18_pool18Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0219 : BasePool := (.node gPool8p18_pool18Part0211
    gPool8p18_pool18Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0220 : BasePool := (.node gPool8p18_pool18Part0204
    gPool8p18_pool18Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0221 : BasePool := (.leaf ⟨((8837, -3700,
    2884), (-260, 5755, 8180), (-4684, -7300, 4987)), 2, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0222 : BasePool := (.leaf ⟨((5755, -8180, 260),
    (-5596, -4165, -7172), (5972, 3980, -6971)), 2, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0223 : BasePool := (.node gPool8p18_pool18Part0221
    gPool8p18_pool18Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0224 : BasePool := (.leaf ⟨((-8075, -1880,
    5600), (-4376, 8275, -3532), (-3968, -5300, -7501)), 2, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0225 : BasePool := (.leaf ⟨((-8203, 5720,
    304), (2600, 3245, 9100), (5104, 7540, -4147)), 2, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0226 : BasePool := (.node gPool8p18_pool18Part0224
    gPool8p18_pool18Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0227 : BasePool := (.node gPool8p18_pool18Part0223
    gPool8p18_pool18Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0228 : BasePool := (.leaf ⟨((5051,
    -8620, 532), (5732, 2885, -7676), (6460, 4180, 6395)), 2, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0229 : BasePool := (.leaf ⟨((4147, -6380,
    -6496), (-8980, -4045, -1760), (-1504, 6560, -7403)), 2, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0230 : BasePool := (.node gPool8p18_pool18Part0228
    gPool8p18_pool18Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0231 : BasePool := (.leaf ⟨((2555,
    -9580, -1340), (8516, 2885, -4388), (4588, -20, 8891)), 2, 3, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0232 : BasePool := (.leaf ⟨((-7675, 6380,
    700), (2204, 1595, 9628), (6028, 7540, -2629)), 2, 3, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0233 : BasePool := (.node gPool8p18_pool18Part0231
    gPool8p18_pool18Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0234 : BasePool := (.node gPool8p18_pool18Part0230
    gPool8p18_pool18Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0235 : BasePool := (.node gPool8p18_pool18Part0227
    gPool8p18_pool18Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0236 : BasePool := (.leaf ⟨((-5515, 680, 8320), (8296,
    1555,
    5372), (-928, 9860, -1421)), 2, 3, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0237 : BasePool := (.leaf ⟨((5845,
    -7880, -1960), (-40, 2387, -9716), (8120, 5684, 1363)), 2, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0238 : BasePool := (.node gPool8p18_pool18Part0236
    gPool8p18_pool18Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0239 : BasePool := (.leaf ⟨((-4205,
    4060, 8120), (8540, -1267, 5056), (3080, 9056, -2933)), 2, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0240 : BasePool := (.leaf ⟨((-5845, -3160,
    7480), (-6520, -3667, -6644), (4840, -8756, 83)), 2, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0241 : BasePool := (.node gPool8p18_pool18Part0239
    gPool8p18_pool18Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0242 : BasePool := (.node gPool8p18_pool18Part0238
    gPool8p18_pool18Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0243 : BasePool := (.leaf ⟨((5965, 1516, -7888), (6380,
    5075, 5800), (4880, -8488, 2059)), 2, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0244 : BasePool := (.leaf ⟨((8725,
    3664, 3248), (4880, -5965, -6380), (-400, 7148, -6989)), 2, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0245 : BasePool := (.node gPool8p18_pool18Part0243
    gPool8p18_pool18Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0246 : BasePool := (.leaf ⟨((8845,
    2320, -4060), (-3760, 8693, -3224), (2780, 4376, 8557)), 2, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0247 : BasePool := (.leaf ⟨((-3595, -6040,
    7120), (-8680, 4973, -164), (-3440, -6236, -7027)), 2, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0248 : BasePool := (.node gPool8p18_pool18Part0246
    gPool8p18_pool18Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0249 : BasePool := (.node gPool8p18_pool18Part0245
    gPool8p18_pool18Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0250 : BasePool := (.node gPool8p18_pool18Part0242
    gPool8p18_pool18Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0251 : BasePool := (.node gPool8p18_pool18Part0235
    gPool8p18_pool18Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0252 : BasePool := (.node gPool8p18_pool18Part0220
    gPool8p18_pool18Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0253 : BasePool := (.node gPool8p18_pool18Part0189
    gPool8p18_pool18Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0254 : BasePool := (.node gPool8p18_pool18Part0126
    gPool8p18_pool18Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0255 : BasePool := (.leaf ⟨((9395, -2080, 2740), (640,
    -6773, -7336), (3380, 7064,
    -6227)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0256 : BasePool := (.leaf ⟨((-9395, -3440, 20), (2320,
    -6293, 7424), (-2540, 6976, 6707)),
    2, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0257 : BasePool := (.node gPool8p18_pool18Part0255
    gPool8p18_pool18Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0258 : BasePool := (.leaf ⟨((7795, 4708, -4144), (-3940,
    8819, 2608), (4880, -400, 8725)),
    2, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0259 : BasePool := (.leaf ⟨((8725, 2608, -4144), (400,
    -8819, -4708), (-4880, 3940, -7795)), 2, 6,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0260 : BasePool := (.node gPool8p18_pool18Part0258
    gPool8p18_pool18Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0261 : BasePool := (.node gPool8p18_pool18Part0257
    gPool8p18_pool18Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0262 : BasePool := (.leaf ⟨((-3955, 9020, -1760), (-9020,
    -3443, 2624), (1760, 2624,
    9493)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0263 : BasePool := (.leaf ⟨((-5075, 8404, 1928), (-6380,
    -5165, 5720), (5800, 1672,
    7979)), 2, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0264 : BasePool := (.node gPool8p18_pool18Part0262
    gPool8p18_pool18Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0265 : BasePool := (.leaf ⟨((8275, 5368, 1676), (200,
    2699,
    -9632), (-5620, 8000,
    2125)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0266 : BasePool := (.leaf ⟨((-1595, 7540, 6380), (-580,
    -6523, 7564), (9860, 836, 1477)),
    2, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0267 : BasePool := (.node gPool8p18_pool18Part0265
    gPool8p18_pool18Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0268 : BasePool := (.node gPool8p18_pool18Part0264
    gPool8p18_pool18Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0269 : BasePool := (.node gPool8p18_pool18Part0261
    gPool8p18_pool18Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0270 : BasePool := (.leaf ⟨((-205, 8624, 5068), (-7280,
    -3605, 5840),
    (6860, -3568, 6349)), 2, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0271 : BasePool := (.leaf ⟨((7675, 4684, 4388), (-5380,
    965,
    8380), (3500,
    -8788, 3259)), 2, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0272 : BasePool := (.node gPool8p18_pool18Part0270
    gPool8p18_pool18Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0273 : BasePool := (.leaf ⟨((-9205, -3568, 1624), (560,
    -5299, -8468),
    (3880, -7700, 5075)), 2, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0274 : BasePool := (.leaf ⟨((-9005, 4360, 20), (-2600,
    -5333, -8056), (-3500,
    -7256, 5933)), 2, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0275 : BasePool := (.node gPool8p18_pool18Part0273
    gPool8p18_pool18Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0276 : BasePool := (.node gPool8p18_pool18Part0272
    gPool8p18_pool18Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0277 : BasePool := (.leaf ⟨((5125, -4292, -7444), (-1900,
    -9019,
    3892), (-8380, -580, -5435)), 2, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0278 : BasePool := (.leaf ⟨((2555, -1396, -9572), (2020,
    -9605,
    1940), (-9460, -2428, -2171)), 2, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0279 : BasePool := (.node gPool8p18_pool18Part0277
    gPool8p18_pool18Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0280 : BasePool := (.leaf ⟨((2605, -5048, -8236), (9640,
    811, 2552), (-620, -8600, 5075)), 2, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0281 : BasePool := (.leaf ⟨((-7795, -6160, 1180), (3760,
    -3083,
    8744), (-5020, 7256, 4717)), 2, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0282 : BasePool := (.node gPool8p18_pool18Part0280
    gPool8p18_pool18Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0283 : BasePool := (.node gPool8p18_pool18Part0279
    gPool8p18_pool18Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0284 : BasePool := (.node gPool8p18_pool18Part0276
    gPool8p18_pool18Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0285 : BasePool := (.node gPool8p18_pool18Part0269
    gPool8p18_pool18Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0286 : BasePool := (.leaf ⟨((-6955,
    -2584, 6712), (5320, 4435, 7220), (-4840, 8588, -1709)), 2, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0287 : BasePool := (.leaf ⟨((7885, 5452,
    2864), (-2380, 6989, -6752), (-5680, 4640, 6805)), 2, 6, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0288 : BasePool := (.node gPool8p18_pool18Part0286
    gPool8p18_pool18Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0289 : BasePool := (.leaf ⟨((4595,
    -7216, 5188), (3280, 6805, 6560), (-8260, -1312, 5491)), 2, 6, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0290 : BasePool := (.leaf ⟨((2477, -9164,
    -3160), (9164, 3277, -2320), (3160, -2320, 9205)), 3, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0291 : BasePool := (.node gPool8p18_pool18Part0289
    gPool8p18_pool18Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0292 : BasePool := (.node gPool8p18_pool18Part0288
    gPool8p18_pool18Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0293 : BasePool := (.leaf ⟨((-4165, 1180, 9020), (9068,
    -251, 4220), (724, 9932, -965)), 3, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0294 : BasePool := (.leaf ⟨((-7693,
    6076, 2000), (1724, -1043, 9800), (6160, 7880, -245)), 3, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0295 : BasePool := (.node gPool8p18_pool18Part0293
    gPool8p18_pool18Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0296 : BasePool := (.leaf ⟨((6541,
    7088, -2660), (-4880, 6635, 5680), (5788, -2416, 7795)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0297 : BasePool := (.leaf ⟨((6443, -6776,
    3560), (4376, -557, -8980), (6280, 7340, 2605)), 3, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0298 : BasePool := (.node gPool8p18_pool18Part0296
    gPool8p18_pool18Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0299 : BasePool := (.node gPool8p18_pool18Part0295
    gPool8p18_pool18Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0300 : BasePool := (.node gPool8p18_pool18Part0292
    gPool8p18_pool18Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0301 : BasePool := (.leaf ⟨((6293, -3776, 6800), (7424,
    307,
    -6700), (2320, 9260, 2995)), 3, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0302 : BasePool := (.leaf ⟨((3973,
    -7036, -5900), (-8236, -5573, 1100), (-4060, 4420, -8005)), 3, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0303 : BasePool := (.node gPool8p18_pool18Part0301
    gPool8p18_pool18Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0304 : BasePool := (.leaf ⟨((5237, 3616, -7720), (6016,
    -7987, 340), (-6040, -4820, -6355)), 3, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0305 : BasePool := (.leaf ⟨((-1613, 9716, -1760), (8716,
    563, -4880), (-4640, -2320, -8555)), 3, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0306 : BasePool := (.node gPool8p18_pool18Part0304
    gPool8p18_pool18Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0307 : BasePool := (.node gPool8p18_pool18Part0303
    gPool8p18_pool18Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0308 : BasePool := (.leaf ⟨((-5683, -944, 8180), (5744,
    6667, 4760), (-5900, 7400, -3245)), 3, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0309 : BasePool := (.leaf ⟨((7547, -6404, 1460), (6196,
    6203, -4820), (2180, 4540, 8645)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0310 : BasePool := (.node gPool8p18_pool18Part0308
    gPool8p18_pool18Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0311 : BasePool := (.leaf ⟨((-1165, 3280, 9380), (9232,
    3851, -200), (-3676, 8632, -3475)), 3, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0312 : BasePool := (.leaf ⟨((6955, -4360, -5720), (-3752,
    4589, -8060), (6136, 7748, 1555)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0313 : BasePool := (.node gPool8p18_pool18Part0311
    gPool8p18_pool18Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0314 : BasePool := (.node gPool8p18_pool18Part0310
    gPool8p18_pool18Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0315 : BasePool := (.node gPool8p18_pool18Part0307
    gPool8p18_pool18Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0316 : BasePool := (.node gPool8p18_pool18Part0300
    gPool8p18_pool18Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0317 : BasePool := (.node gPool8p18_pool18Part0285
    gPool8p18_pool18Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0318 : BasePool := (.leaf ⟨((-2285, 8120, 5380), (-1672,
    -5771, 8000), (9596, 928,
    2675)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0319 : BasePool := (.leaf ⟨((8435, 4480, -2980), (-4352,
    8939, 1120), (3164, 352, 9485)),
    3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0320 : BasePool := (.node gPool8p18_pool18Part0318
    gPool8p18_pool18Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0321 : BasePool := (.leaf ⟨((-5491, 7312, -4060), (-7120,
    -6635, -2320), (-4388, 1616,
    8845)), 3, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0322 : BasePool := (.leaf ⟨((-1235, 4820, 8680), (-8492,
    4019, -3440), (-5144, -7792,
    3595)), 3, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0323 : BasePool := (.node gPool8p18_pool18Part0321
    gPool8p18_pool18Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0324 : BasePool := (.node gPool8p18_pool18Part0320
    gPool8p18_pool18Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0325 : BasePool := (.leaf ⟨((8389, 3452, -4220), (4820,
    -8315, 2780),
    (-2548, -4364, -8635)), 3, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0326 : BasePool := (.leaf ⟨((-8173, -764, 5720), (2236,
    8723, 4360),
    (-5320, 4840, -6955)), 3, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0327 : BasePool := (.node gPool8p18_pool18Part0325
    gPool8p18_pool18Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0328 : BasePool := (.leaf ⟨((-1421, 5372, 8320), (9860,
    1555, 680),
    (-928, 8296, -5515)), 3, 1, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0329 : BasePool := (.leaf ⟨((8627, -1364, 4880), (-5036,
    -3373, 7960), (560,
    -9320, -3595)), 3, 1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0330 : BasePool := (.node gPool8p18_pool18Part0328
    gPool8p18_pool18Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0331 : BasePool := (.node gPool8p18_pool18Part0327
    gPool8p18_pool18Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0332 : BasePool := (.node gPool8p18_pool18Part0324
    gPool8p18_pool18Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0333 : BasePool := (.leaf ⟨((235, 1280, -9920), (-7168,
    -6899, -1060), (-6976, 7132, 755)), 3, 1, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0334 : BasePool := (.leaf ⟨((-3115, 5320, 7880), (-1064,
    8045,
    -5852), (-9448, -2660, -1939)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0335 : BasePool := (.node gPool8p18_pool18Part0333
    gPool8p18_pool18Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0336 : BasePool := (.leaf ⟨((3539, -9260, 1352), (4652,
    2995, 8336), (-8120, -2320, 5365)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0337 : BasePool := (.leaf ⟨((-9043, -1460, -4024),
    (-3980,
    -595, 9160), (-1576, 9880, -43)), 3, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0338 : BasePool := (.node gPool8p18_pool18Part0336
    gPool8p18_pool18Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0339 : BasePool := (.node gPool8p18_pool18Part0335
    gPool8p18_pool18Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0340 : BasePool := (.leaf ⟨((1709, -9320, 3212),
    (-8312, -3115, -4616), (5300, -1880, -8275)), 3, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0341 : BasePool := (.leaf ⟨((-7403, 1760, 6496),
    (6560, 4045, 6380), (-1504, 8980, -4147)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0342 : BasePool := (.node gPool8p18_pool18Part0340
    gPool8p18_pool18Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0343 : BasePool := (.leaf ⟨((8813, 3880, -2716),
    (3880, -9205, -560), (-2716, -560, -9613)), 3, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0344 : BasePool := (.leaf ⟨((9203, -3920, -196),
    (3920, 9205, -40), (196, -40, 10003)), 3, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0345 : BasePool := (.node gPool8p18_pool18Part0343
    gPool8p18_pool18Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0346 : BasePool := (.node gPool8p18_pool18Part0342
    gPool8p18_pool18Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0347 : BasePool := (.node gPool8p18_pool18Part0339
    gPool8p18_pool18Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0348 : BasePool := (.node gPool8p18_pool18Part0332
    gPool8p18_pool18Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0349 : BasePool := (.leaf ⟨((2699, -8000, -5368), (9632,
    2125, 1676), (-200, -5620, 8275)), 3, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0350 : BasePool := (.leaf ⟨((-9787, 1420, -1516), (2020,
    4805, -8540), (-484, -8660, -4987)), 3, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0351 : BasePool := (.node gPool8p18_pool18Part0349
    gPool8p18_pool18Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0352 : BasePool := (.leaf ⟨((7675, -5620, 3100), (-6076,
    -4805, 6332), (-2068, -6740, -7099)), 3, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0353 : BasePool := (.leaf ⟨((8659, 2900, -4088), (-5012,
    5075, -7016), (40, 8120, 5845)), 3, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0354 : BasePool := (.node gPool8p18_pool18Part0352
    gPool8p18_pool18Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0355 : BasePool := (.node gPool8p18_pool18Part0351
    gPool8p18_pool18Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0356 : BasePool := (.leaf ⟨((8627, -560, 5036), (-4880,
    -3595, 7960), (1364, -9320, -3373)), 3, 2, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0357 : BasePool := (.leaf ⟨((-3571, 9040, 2372), (-9328,
    -3605, -304), (580, -2320, 9715)), 3, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0358 : BasePool := (.node gPool8p18_pool18Part0356
    gPool8p18_pool18Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0359 : BasePool := (.leaf ⟨((5075, -7880, 3500), (1624,
    -3115, -9368), (8468, 5320, -301)), 3, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0360 : BasePool := (.leaf ⟨((9779, 1900, -928), (1172,
    -8525, -5104), (-1760, 4880, -8555)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0361 : BasePool := (.node gPool8p18_pool18Part0359
    gPool8p18_pool18Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0362 : BasePool := (.node gPool8p18_pool18Part0358
    gPool8p18_pool18Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0363 : BasePool := (.node gPool8p18_pool18Part0355
    gPool8p18_pool18Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0364 : BasePool := (.leaf ⟨((6203, -4820, -6196), (-4540,
    -8645, 2180), (-6404, 1460,
    -7547)), 3, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0365 : BasePool := (.leaf ⟨((-3667, 6520, 6644), (3160,
    -5845, 7480), (8756, 4840, 83)),
    3, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0366 : BasePool := (.node gPool8p18_pool18Part0364
    gPool8p18_pool18Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0367 : BasePool := (.leaf ⟨((3221, -8240, -4672), (-4528,
    2995, -8404), (8320, 4820,
    -2765)), 3, 2, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0368 : BasePool := (.leaf ⟨((-9715, -1280, -2020), (1856,
    -9365, -2992), (-1508, -3280,
    9331)), 3, 2, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0369 : BasePool := (.node gPool8p18_pool18Part0367
    gPool8p18_pool18Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0370 : BasePool := (.node gPool8p18_pool18Part0366
    gPool8p18_pool18Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0371 : BasePool := (.leaf ⟨((1555, -4420, -8840), (9724,
    2285, 568),
    (1768, -8680, 4651)), 3, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0372 : BasePool := (.leaf ⟨((-9989, 140, -548), (-548,
    -4795, 8764), (-140,
    8780, 4795)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0373 : BasePool := (.node gPool8p18_pool18Part0371
    gPool8p18_pool18Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0374 : BasePool := (.leaf ⟨((-3973, 580, 9164), (2740,
    9605,
    580), (-8764,
    2740, -3973)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0375 : BasePool := (.leaf ⟨((8315, -4820, 2780), (-5156,
    -4795, 7108), (-2092, -7340,
    -6469)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0376 : BasePool := (.node gPool8p18_pool18Part0374
    gPool8p18_pool18Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0377 : BasePool := (.node gPool8p18_pool18Part0373
    gPool8p18_pool18Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0378 : BasePool := (.node gPool8p18_pool18Part0370
    gPool8p18_pool18Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0379 : BasePool := (.node gPool8p18_pool18Part0363
    gPool8p18_pool18Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0380 : BasePool := (.node gPool8p18_pool18Part0348
    gPool8p18_pool18Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0381 : BasePool := (.node gPool8p18_pool18Part0317
    gPool8p18_pool18Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0382 : BasePool := (.leaf ⟨((-1709, 7220,
    6712), (8588, 4435, -2584), (-4840, 5320, -6955)), 3, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0383 : BasePool := (.leaf ⟨((-8275, 5620, 200),
    (-1676, -2125, -9632), (-5368, -8000, 2699)), 3, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0384 : BasePool := (.node gPool8p18_pool18Part0382
    gPool8p18_pool18Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0385 : BasePool := (.leaf ⟨((-8645, 980,
    -4940), (1724, -8645, -4732), (-4732, -4940, 7301)), 3, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0386 : BasePool := (.leaf ⟨((8819, -4640,
    -892), (-4192, -8555, 3056), (-2180, -2320, -9485)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0387 : BasePool := (.node gPool8p18_pool18Part0385
    gPool8p18_pool18Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0388 : BasePool := (.node gPool8p18_pool18Part0384
    gPool8p18_pool18Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0389 : BasePool := (.leaf ⟨((-8149, -4040, -4168), (232,
    -7405, 6724), (-5800, 5380, 6125)), 3, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0390 : BasePool := (.leaf ⟨((-4045, 8980, 1760), (8084,
    2605, 5288), (4288, 3560, -8309)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0391 : BasePool := (.node gPool8p18_pool18Part0389
    gPool8p18_pool18Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0392 : BasePool := (.leaf ⟨((-2605, 6280, 7340), (7624,
    6005, -2432), (-5932, 4960, -6349)), 3, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0393 : BasePool := (.leaf ⟨((6227, -3380, 7064), (-2740,
    -9395, -2080), (7336, -640, -6773)), 3, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0394 : BasePool := (.node gPool8p18_pool18Part0392
    gPool8p18_pool18Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0395 : BasePool := (.node gPool8p18_pool18Part0391
    gPool8p18_pool18Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0396 : BasePool := (.node gPool8p18_pool18Part0388
    gPool8p18_pool18Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0397 : BasePool := (.leaf ⟨((-4499, -280, 8932), (2632,
    9515, 1624), (-8540, 3080, -4205)), 3, 3,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0398 : BasePool := (.leaf ⟨((-5779, 7900, 2072), (1828,
    3725, -9104), (-7960, -4880, -3595)), 3, 3, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0399 : BasePool := (.node gPool8p18_pool18Part0397
    gPool8p18_pool18Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0400 : BasePool := (.leaf ⟨((-8147, 5720, -1004), (-200,
    -2005, -9800), (-5804, -7960, 1747)), 3, 3,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0401 : BasePool := (.leaf ⟨((6541, 2660, -7088), (-5788,
    7795, -2416), (4880, 5680, 6635)), 3, 3, 21,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0402 : BasePool := (.node gPool8p18_pool18Part0400
    gPool8p18_pool18Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0403 : BasePool := (.node gPool8p18_pool18Part0399
    gPool8p18_pool18Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0404 : BasePool := (.leaf ⟨((-7979, -5800, 1672), (-1928,
    5075, 8404), (-5720, 6380,
    -5165)), 3, 3, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0405 : BasePool := (.leaf ⟨((-9275, -2380, -2900),
    (-1724,
    -4165, 8932), (-3332, 8780,
    3451)), 3, 3, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0406 : BasePool := (.node gPool8p18_pool18Part0404
    gPool8p18_pool18Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0407 : BasePool := (.leaf ⟨((-9995, 80, -440), (304,
    8435,
    -5372), (328, -5380,
    -8429)), 3, 3, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0408 : BasePool := (.leaf ⟨((3323, -3500, -8764), (9380,
    2245, 2660), (1036, -9100,
    4027)), 3, 3, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0409 : BasePool := (.node gPool8p18_pool18Part0407
    gPool8p18_pool18Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0410 : BasePool := (.node gPool8p18_pool18Part0406
    gPool8p18_pool18Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0411 : BasePool := (.node gPool8p18_pool18Part0403
    gPool8p18_pool18Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0412 : BasePool := (.node gPool8p18_pool18Part0396
    gPool8p18_pool18Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0413 : BasePool := (.leaf ⟨((-7181, -4960, -4892), (608,
    -7445, 6656), (-6940, 4480, 5645)), 3, 3, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0414 : BasePool := (.leaf ⟨((-5485, -2204, 8072), (-2020,
    9715, 1280), (-8120, -928, -5771)), 3, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0415 : BasePool := (.node gPool8p18_pool18Part0413
    gPool8p18_pool18Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0416 : BasePool := (.leaf ⟨((9325, 356, -3608), (-3620,
    365, -9320), (-200, 9992, 469)), 3, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0417 : BasePool := (.leaf ⟨((1805, 640, -9820), (9440,
    -2933,
    1544), (-2780, -9544, -1133)), 3, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0418 : BasePool := (.node gPool8p18_pool18Part0416
    gPool8p18_pool18Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0419 : BasePool := (.node gPool8p18_pool18Part0415
    gPool8p18_pool18Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0420 : BasePool := (.leaf ⟨((-595, -1256, 9908),
    (9880, -1525, 400), (1460, 9808, 1331)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0421 : BasePool := (.leaf ⟨((-3445, 9376, -568), (-8320,
    -2765, 4820), (4360, 2132, 8749)), 3, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0422 : BasePool := (.node gPool8p18_pool18Part0420
    gPool8p18_pool18Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0423 : BasePool := (.leaf ⟨((-6805, -2864, 6752), (5680,
    -7885, 2380), (4640, 5452, 6989)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0424 : BasePool := (.leaf ⟨((-7795, 2416, -5788), (5680,
    6635,
    -4880), (2660, -7088, -6541)), 3, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0425 : BasePool := (.node gPool8p18_pool18Part0423
    gPool8p18_pool18Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0426 : BasePool := (.node gPool8p18_pool18Part0422
    gPool8p18_pool18Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0427 : BasePool := (.node gPool8p18_pool18Part0419
    gPool8p18_pool18Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0428 : BasePool := (.leaf ⟨((-725, -232,
    9976), (-9800, 1901, -668), (-1880, -9820, -365)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0429 : BasePool := (.leaf ⟨((-7435, -4304,
    -5128), (2320, -8845, 4060), (-6280, 1828, 7571)), 3, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0430 : BasePool := (.node gPool8p18_pool18Part0428
    gPool8p18_pool18Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0431 : BasePool := (.leaf ⟨((595,
    -9880, -1460), (9160, -43, 4024), (-3980, -1576, 9043)), 3, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0432 : BasePool := (.leaf ⟨((5755, 2636,
    -7748), (-3620, -7675, -5300), (-7340, 5852, -3461)), 3, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0433 : BasePool := (.node gPool8p18_pool18Part0431
    gPool8p18_pool18Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0434 : BasePool := (.node gPool8p18_pool18Part0430
    gPool8p18_pool18Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0435 : BasePool := (.leaf ⟨((9715, 2204, 928), (2020,
    -5485,
    -8120), (-1280, 8072, -5771)), 3, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0436 : BasePool := (.leaf ⟨((8315, -1508, -5356), (-3380,
    -9019, -2708), (-4420, 4060, -8005)), 3, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0437 : BasePool := (.node gPool8p18_pool18Part0435
    gPool8p18_pool18Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0438 : BasePool := (.leaf ⟨((-3245, 6860, 6520), (5900,
    -3923, 7064), (7400, 6136, -2773)), 3, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0439 : BasePool := (.leaf ⟨((-7435, -2696, 6128), (6280,
    365, 7780), (-2320, 9628, 1421)), 3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0440 : BasePool := (.node gPool8p18_pool18Part0438
    gPool8p18_pool18Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0441 : BasePool := (.node gPool8p18_pool18Part0437
    gPool8p18_pool18Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0442 : BasePool := (.node gPool8p18_pool18Part0434
    gPool8p18_pool18Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0443 : BasePool := (.node gPool8p18_pool18Part0427
    gPool8p18_pool18Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0444 : BasePool := (.node gPool8p18_pool18Part0412
    gPool8p18_pool18Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0445 : BasePool := (.leaf ⟨((-4595, 4928, 7396), (4640,
    -5771, 6728), (7580, 6520,
    365)), 3, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0446 : BasePool := (.leaf ⟨((6125, -7784, 1412), (7880,
    5845, -1960), (700, 2312, 9709)),
    3, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0447 : BasePool := (.node gPool8p18_pool18Part0445
    gPool8p18_pool18Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0448 : BasePool := (.leaf ⟨((-7685, -3364, 5452), (4820,
    -8645, 1460), (4220, 3748,
    8261)), 3, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0449 : BasePool := (.leaf ⟨((-7955, -2248, -5636), (-760,
    9589, -2752), (6020, -1760,
    -7795)), 3, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0450 : BasePool := (.node gPool8p18_pool18Part0448
    gPool8p18_pool18Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0451 : BasePool := (.node gPool8p18_pool18Part0447
    gPool8p18_pool18Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0452 : BasePool := (.leaf ⟨((-9845, 224, 1768), (1280,
    7795,
    6140),
    (-1240, 6268, -7699)), 3, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0453 : BasePool := (.leaf ⟨((-8845, -4292, 1856), (4540,
    -6931, 5608),
    (-1120, 5800, 8075)), 3, 6, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0454 : BasePool := (.node gPool8p18_pool18Part0452
    gPool8p18_pool18Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0455 : BasePool := (.leaf ⟨((7675, 428, -6404), (-700,
    9979,
    -172),
    (6380, 580, 7685)), 3, 6, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0456 : BasePool := (.leaf ⟨((235, -8704, -4928), (1280,
    4915, -8620), (9920,
    -428, 1229)), 3, 6, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0457 : BasePool := (.node gPool8p18_pool18Part0455
    gPool8p18_pool18Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0458 : BasePool := (.node gPool8p18_pool18Part0454
    gPool8p18_pool18Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0459 : BasePool := (.node gPool8p18_pool18Part0451
    gPool8p18_pool18Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0460 : BasePool := (.leaf ⟨((-9605, -340, -2780), (-2780,
    2363, 9316), (340, 9716, -2363)), 3, 6, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0461 : BasePool := (.leaf ⟨((-4235, -1144, 8992), (-7480,
    -5165,
    -4180), (5120, -8492, 1331)), 3, 6, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0462 : BasePool := (.node gPool8p18_pool18Part0460
    gPool8p18_pool18Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0463 : BasePool := (.leaf ⟨((8845, -4672, 196), (4640,
    8821,
    872), (-580, -680, 9965)), 3, 6, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0464 : BasePool := (.leaf ⟨((-9275, -892, -3644), (3700,
    -3781, -8492),
    (-620, -9220, 3835)), 3, 6, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0465 : BasePool := (.node gPool8p18_pool18Part0463
    gPool8p18_pool18Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0466 : BasePool := (.node gPool8p18_pool18Part0462
    gPool8p18_pool18Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0467 : BasePool := (.leaf ⟨((-4205, 5348, 7336), (4060,
    8339, -3752), (-8120, 1400, -5675)), 3, 6, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0468 : BasePool := (.leaf ⟨((-9365, 80, -3520), (2768,
    6349,
    -7220), (2176, -7732, -5965)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0469 : BasePool := (.node gPool8p18_pool18Part0467
    gPool8p18_pool18Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0470 : BasePool := (.leaf ⟨((-5261, 8252, -2080), (5180,
    1165, -8480), (-6752, -5536, -4885)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0471 : BasePool := (.leaf ⟨((-3347, 6404, 6920), (-9404,
    -2797, -1960), (680, -7160, 6955)), 4, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0472 : BasePool := (.node gPool8p18_pool18Part0470
    gPool8p18_pool18Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0473 : BasePool := (.node gPool8p18_pool18Part0469
    gPool8p18_pool18Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0474 : BasePool := (.node gPool8p18_pool18Part0466
    gPool8p18_pool18Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0475 : BasePool := (.node gPool8p18_pool18Part0459
    gPool8p18_pool18Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0476 : BasePool := (.leaf ⟨((8845, 2960, 3620), (3248,
    -9461, -200), (3364, 1352, -9325)), 4, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0477 : BasePool := (.leaf ⟨((-6061, 5452, 5800), (-3700,
    4525, -8120), (-7048, -7064, -725)), 4, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0478 : BasePool := (.node gPool8p18_pool18Part0476
    gPool8p18_pool18Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0479 : BasePool := (.leaf ⟨((-7403, -1504, 6560), (-6496,
    4147, -6380), (-1760, -8980, -4045)), 4, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0480 : BasePool := (.leaf ⟨((-8891, -4588, 20), (-1340,
    2555, -9580), (4388, -8516, -2885)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0481 : BasePool := (.node gPool8p18_pool18Part0479
    gPool8p18_pool18Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0482 : BasePool := (.node gPool8p18_pool18Part0478
    gPool8p18_pool18Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0483 : BasePool := (.leaf ⟨((5299, -3568, 7700), (-560,
    -9205, -3880), (8468, 1624, -5075)), 4, 1,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0484 : BasePool := (.leaf ⟨((-1453, 6196, 7720), (-1396,
    -7853, 6040), (9800, -200, 2005)), 4, 1, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0485 : BasePool := (.node gPool8p18_pool18Part0483
    gPool8p18_pool18Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0486 : BasePool := (.leaf ⟨((8627, 3136, -3980), (-4864,
    2923, -8240), (-1420, 9040, 4045)), 4, 1,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0487 : BasePool := (.leaf ⟨((-8659, -5012, 40), (2900,
    -5075, -8120), (4088, -7016, 5845)), 4, 1, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0488 : BasePool := (.node gPool8p18_pool18Part0486
    gPool8p18_pool18Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0489 : BasePool := (.node gPool8p18_pool18Part0485
    gPool8p18_pool18Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0490 : BasePool := (.node gPool8p18_pool18Part0482
    gPool8p18_pool18Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0491 : BasePool := (.leaf ⟨((-8749, -2132, 4360), (4820,
    -2765, 8320), (-568, 9376,
    3445)), 4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0492 : BasePool := (.leaf ⟨((1907, -8624, -4700), (-176,
    4757, -8800), (9820, 1760, 755)),
    4, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0493 : BasePool := (.node gPool8p18_pool18Part0491
    gPool8p18_pool18Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0494 : BasePool := (.leaf ⟨((-8749, 568, -4820), (4360,
    -3445, -8320), (-2132, -9376,
    2765)), 4, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0495 : BasePool := (.leaf ⟨((2549, 4432, -8600), (-5680,
    7885, 2380), (7832, 4276, 4525)),
    4, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0496 : BasePool := (.node gPool8p18_pool18Part0494
    gPool8p18_pool18Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0497 : BasePool := (.node gPool8p18_pool18Part0493
    gPool8p18_pool18Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0498 : BasePool := (.leaf ⟨((-4045, -1760, 8980), (-4288,
    -8309, -3560), (8084,
    -5288, 2605)), 4, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0499 : BasePool := (.leaf ⟨((-9043, 1576, -3980), (4024,
    -43, -9160), (-1460,
    -9880, -595)), 4, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0500 : BasePool := (.node gPool8p18_pool18Part0498
    gPool8p18_pool18Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0501 : BasePool := (.leaf ⟨((5491, 4388, -7120), (4060,
    -8845, -2320),
    (-7312, -1616, -6635)), 4, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0502 : BasePool := (.leaf ⟨((-8581, -3308, 3940), (4700,
    -1925, 8620),
    (-2092, 9244, 3205)), 4, 1, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0503 : BasePool := (.node gPool8p18_pool18Part0501
    gPool8p18_pool18Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0504 : BasePool := (.node gPool8p18_pool18Part0500
    gPool8p18_pool18Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0505 : BasePool := (.node gPool8p18_pool18Part0497
    gPool8p18_pool18Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0506 : BasePool := (.node gPool8p18_pool18Part0490
    gPool8p18_pool18Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0507 : BasePool := (.node gPool8p18_pool18Part0475
    gPool8p18_pool18Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0508 : BasePool := (.node gPool8p18_pool18Part0444
    gPool8p18_pool18Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0509 : BasePool := (.node gPool8p18_pool18Part0381
    gPool8p18_pool18Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p18_pool18Part0510 : BasePool := (.node gPool8p18_pool18Part0254
    gPool8p18_pool18Part0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool8p18_pool18Part0510

theorem pool18_ok : poolValid 23 29 dirs23 dirs29 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
