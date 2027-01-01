/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p103 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool103` for the quad geo pool8p103 case. -/
noncomputable abbrev gPool8p103_pool103_part_0000 : BasePool := (.leaf ⟨((-9205, 1624, 3568), (3880,
    5075, 7700), (-560, 8468, -5299)), 4, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0001 : BasePool := (.leaf ⟨((-1925, -5764, -7948),
    (8620,
    2885,
    -4180), (4700, -7652, 4411)), 4, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0002 : BasePool := (.node gPool8p103_pool103_part_0000
    gPool8p103_pool103_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0003 : BasePool := (.leaf ⟨((-9205, -1624, -3568),
    (-3880,
    5075, 7700), (560, 8468, -5299)), 1, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0004 : BasePool := (.leaf ⟨((1165, -8768, -4676),
    (9920,
    1301,
    32), (580, -4640, 8845)), 1, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0005 : BasePool := (.node gPool8p103_pool103_part_0003
    gPool8p103_pool103_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0006 : BasePool := (.node gPool8p103_pool103_part_0002
    gPool8p103_pool103_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0007 : BasePool := (.leaf ⟨((-7675, -2068, 6076),
    (3100,
    7099, 6332), (-5620, 6740, -4805)), 2, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0008 : BasePool := (.leaf ⟨((-7381, 4792, 4760), (5720,
    685,
    8180), (3592, 8756, -3245)), 3, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0009 : BasePool := (.node gPool8p103_pool103_part_0007
    gPool8p103_pool103_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0010 : BasePool := (.leaf ⟨((-7099, -6332, -3100),
    (6740,
    -4805, -5620), (2068, -6076, 7675)), 3, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0011 : BasePool := (.leaf ⟨((9845, 1280, -1240),
    (-1760,
    8077,
    -5636), (280, 5764, 8173)), 1, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0012 : BasePool := (.node gPool8p103_pool103_part_0010
    gPool8p103_pool103_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0013 : BasePool := (.node gPool8p103_pool103_part_0009
    gPool8p103_pool103_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0014 : BasePool := (.node gPool8p103_pool103_part_0006
    gPool8p103_pool103_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0015 : BasePool := (.leaf ⟨((6355, -7480,
    -1940), (-4904, -5845, 6472), (-5972, -3160, -7379)), 3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0016 : BasePool := (.leaf ⟨((-755, -6800,
    -7300), (1520, 7157, -6824), (9860, -1624, 493)), 2, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0017 : BasePool := (.node gPool8p103_pool103_part_0015
    gPool8p103_pool103_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0018 : BasePool := (.leaf ⟨((-9995, -80,
    -440), (-400, -2803, 9596), (-200, 9604, 2797)), 1, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0019 : BasePool := (.leaf ⟨((-3245, -4760, -8180),
    (7400, -6667, 944), (-5900, -5744, 5683)), 1, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0020 : BasePool := (.node gPool8p103_pool103_part_0018
    gPool8p103_pool103_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0021 : BasePool := (.node gPool8p103_pool103_part_0017
    gPool8p103_pool103_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0022 : BasePool := (.leaf ⟨((1915, 8236,
    -5348), (9820, -1595, 1060), (20, -5452, -8389)), 1, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0023 : BasePool := (.leaf ⟨((-83, -9944, -1100),
    (-3256, 1067, -9400), (9460, 280, -3245)), 1, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0024 : BasePool := (.node gPool8p103_pool103_part_0022
    gPool8p103_pool103_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0025 : BasePool := (.leaf ⟨((8555, -928, -5104),
    (1760, 9779, 1172), (4880, -1900, 8525)), 1, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0026 : BasePool := (.leaf ⟨((-7435, 2696, 6128),
    (-6280,
    365, -7780), (-2320, -9628, 1421)), 1, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0027 : BasePool := (.node gPool8p103_pool103_part_0025
    gPool8p103_pool103_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0028 : BasePool := (.node gPool8p103_pool103_part_0024
    gPool8p103_pool103_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0029 : BasePool := (.node gPool8p103_pool103_part_0021
    gPool8p103_pool103_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0030 : BasePool := (.node gPool8p103_pool103_part_0014
    gPool8p103_pool103_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0031 : BasePool := (.leaf ⟨((-1555, -8296, 5372),
    (-680,
    5515, 8320), (-9860, 928, -1421)), 1, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0032 : BasePool := (.leaf ⟨((-7435, 5128, 4304), (6280,
    7571, 1828), (-2320, 4060, -8845)), 3, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0033 : BasePool := (.node gPool8p103_pool103_part_0031
    gPool8p103_pool103_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0034 : BasePool := (.leaf ⟨((-9995, 80, 440), (400,
    -2803,
    9596), (200, 9604, 2797)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0035 : BasePool := (.leaf ⟨((5365, 2320, 8120), (-7792,
    5069, 3700), (-3256, -8308, 4525)), 2, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0036 : BasePool := (.node gPool8p103_pool103_part_0034
    gPool8p103_pool103_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0037 : BasePool := (.node gPool8p103_pool103_part_0033
    gPool8p103_pool103_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0038 : BasePool := (.leaf ⟨((3277, 2320, 9164), (2320,
    9205, -3160), (-9164, 3160, 2477)), 2, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0039 : BasePool := (.leaf ⟨((5365, 6728, 5104), (-7480,
    979, 6572), (3920, -7340, 5555)), 3, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0040 : BasePool := (.node gPool8p103_pool103_part_0038
    gPool8p103_pool103_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0041 : BasePool := (.leaf ⟨((8627, -4960, -1036),
    (-4640,
    -8555, 2320), (-2036, -1520, -9677)), 1, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0042 : BasePool := (.leaf ⟨((4165, 4468, 7924), (-6820,
    7301, -532), (-6020, -5180, 6085)), 1, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0043 : BasePool := (.node gPool8p103_pool103_part_0041
    gPool8p103_pool103_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0044 : BasePool := (.node gPool8p103_pool103_part_0040
    gPool8p103_pool103_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0045 : BasePool := (.node gPool8p103_pool103_part_0037
    gPool8p103_pool103_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0046 : BasePool := (.leaf ⟨((-2555, 4588, -8516),
    (1340,
    8891, 4388), (9580, -20, -2885)),
    1, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0047 : BasePool := (.leaf ⟨((7795, 6268, -224), (6140,
    -7699, -1768), (-1280, 1240, -9845)), 1, 6,
    21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0048 : BasePool := (.node gPool8p103_pool103_part_0046
    gPool8p103_pool103_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0049 : BasePool := (.leaf ⟨((-6835, -7280, 620),
    (-6448,
    5611, -5200), (3436, -3952, -8525)), 3,
    1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0050 : BasePool := (.leaf ⟨((-8627, 2864, 4180), (3664,
    9227, 1240), (-3500, 2600, -9005)), 3, 1, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0051 : BasePool := (.node gPool8p103_pool103_part_0049
    gPool8p103_pool103_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0052 : BasePool := (.node gPool8p103_pool103_part_0048
    gPool8p103_pool103_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0053 : BasePool := (.leaf ⟨((8627, -3980, -3136),
    (-1420,
    4045, -9040), (4864, 8240, 2923)),
    3, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0054 : BasePool := (.leaf ⟨((1907, -4700, 8624), (9820,
    755, -1760), (176, 8800, 4757)), 3, 3, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0055 : BasePool := (.node gPool8p103_pool103_part_0053
    gPool8p103_pool103_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0056 : BasePool := (.leaf ⟨((5683, -7444, 3520),
    (-8044,
    -5933, 440), (1760, -3080, -9355)), 3, 4,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0057 : BasePool := (.leaf ⟨((8845, 4640, 580), (-4672,
    8821, 680), (-196, -872, 9965)), 3, 4, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0058 : BasePool := (.node gPool8p103_pool103_part_0056
    gPool8p103_pool103_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0059 : BasePool := (.node gPool8p103_pool103_part_0055
    gPool8p103_pool103_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0060 : BasePool := (.node gPool8p103_pool103_part_0052
    gPool8p103_pool103_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0061 : BasePool := (.node gPool8p103_pool103_part_0045
    gPool8p103_pool103_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0062 : BasePool := (.node gPool8p103_pool103_part_0030
    gPool8p103_pool103_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0063 : BasePool := (.leaf ⟨((-9541, -1412, 2660),
    (-2900,
    1925,
    -9380), (812, -9716, -2245)), 3, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0064 : BasePool := (.leaf ⟨((5485, -7708, 3256),
    (-7780,
    -6131,
    -1408), (3080, -1760, -9355)), 3, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0065 : BasePool := (.node gPool8p103_pool103_part_0063
    gPool8p103_pool103_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0066 : BasePool := (.leaf ⟨((7885, 2864, 5452), (-5680,
    6805, 4640), (-2380, -6752, 6989)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0067 : BasePool := (.leaf ⟨((-1043, 7880, -6076),
    (9800,
    -245,
    -2000), (-1724, -6160, -7693)), 4, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0068 : BasePool := (.node gPool8p103_pool103_part_0066
    gPool8p103_pool103_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0069 : BasePool := (.node gPool8p103_pool103_part_0065
    gPool8p103_pool103_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0070 : BasePool := (.leaf ⟨((-5573, 1100, -8236),
    (-4420, 8005, 4060), (7036, 5900, -3973)), 4, 3, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0071 : BasePool := (.leaf ⟨((9205, 560, -3880), (3568,
    -5299, 7700), (-1624, -8468, -5075)), 4, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0072 : BasePool := (.node gPool8p103_pool103_part_0070
    gPool8p103_pool103_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0073 : BasePool := (.leaf ⟨((-2285, 9596, -1672),
    (5380, 2675, 8000), (8120, 928, -5771)), 4, 5, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0074 : BasePool := (.leaf ⟨((-9395, 20, 3440), (-2540,
    6707, -6976), (-2320, -7424, -6293)), 4, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0075 : BasePool := (.node gPool8p103_pool103_part_0073
    gPool8p103_pool103_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0076 : BasePool := (.node gPool8p103_pool103_part_0072
    gPool8p103_pool103_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0077 : BasePool := (.node gPool8p103_pool103_part_0069
    gPool8p103_pool103_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0078 : BasePool := (.leaf ⟨((43,
    6040, -7976), (-760, 7955, 6020), (9976, 580, 493)), 1, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0079 : BasePool := (.leaf ⟨((773, -9460,
    3164), (3940, 3205, 8620), (-9164, 580, 3973)), 1, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0080 : BasePool := (.node gPool8p103_pool103_part_0078
    gPool8p103_pool103_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0081 : BasePool := (.leaf ⟨((-9595, 980,
    2660), (196, 9595, -2828), (-2828, -2660, -9221)), 1, 3, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0082 : BasePool := (.leaf ⟨((-6805, 6752,
    2864), (4640, 6989, -5452), (-5680, -2380, -7885)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0083 : BasePool := (.node gPool8p103_pool103_part_0081
    gPool8p103_pool103_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0084 : BasePool := (.node gPool8p103_pool103_part_0080
    gPool8p103_pool103_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0085 : BasePool := (.leaf ⟨((-6955, -6712, -2584),
    (4840,
    -1709, -8588), (5320, -7220, 4435)), 1, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0086 : BasePool := (.leaf ⟨((2699, 9632, -200), (8000,
    -2125, 5620), (5368, -1676, -8275)), 2, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0087 : BasePool := (.node gPool8p103_pool103_part_0085
    gPool8p103_pool103_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0088 : BasePool := (.leaf ⟨((-3347, -6920, 6404),
    (-680,
    6955, 7160), (-9404, 1960, -2797)), 2, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0089 : BasePool := (.leaf ⟨((5621, 7472, -3560), (3440,
    1805, 9220), (7528, -6404, -1555)), 2, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0090 : BasePool := (.node gPool8p103_pool103_part_0088
    gPool8p103_pool103_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0091 : BasePool := (.node gPool8p103_pool103_part_0087
    gPool8p103_pool103_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0092 : BasePool := (.node gPool8p103_pool103_part_0084
    gPool8p103_pool103_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0093 : BasePool := (.node gPool8p103_pool103_part_0077
    gPool8p103_pool103_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0094 : BasePool := (.leaf ⟨((5755, 8044, 1508), (-7780,
    4805, 4060), (2540, -3508, 9019)),
    2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0095 : BasePool := (.leaf ⟨((-9605, 2780, 340), (2764,
    9605, -452), (-452, -340, -9989)), 3, 3, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0096 : BasePool := (.node gPool8p103_pool103_part_0094
    gPool8p103_pool103_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0097 : BasePool := (.leaf ⟨((2797, 9020, 3304), (-9220,
    1555, 3560), (2696, -4040, 8747)), 3, 3, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0098 : BasePool := (.leaf ⟨((9677, 2464, 620), (64,
    -2677,
    9640), (2540, -9320, -2605)), 3, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0099 : BasePool := (.node gPool8p103_pool103_part_0097
    gPool8p103_pool103_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0100 : BasePool := (.node gPool8p103_pool103_part_0096
    gPool8p103_pool103_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0101 : BasePool := (.leaf ⟨((3851, 9232, 200), (3280,
    -1165, -9380), (-8632, 3676, -3475)), 3, 4,
    21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0102 : BasePool := (.leaf ⟨((6355, -4360, -6380),
    (7480,
    1397, 6496), (-1940, -8896, 4147)), 3, 5, 23,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0103 : BasePool := (.node gPool8p103_pool103_part_0101
    gPool8p103_pool103_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0104 : BasePool := (.leaf ⟨((5075, -3500, -7880), (812,
    -8909, 4480), (-8584, -2912, -4235)), 4, 1,
    14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0105 : BasePool := (.leaf ⟨((-5381, -8260, -1708),
    (5908,
    -2245, -7756), (6020, -5180, 6085)), 4, 2, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0106 : BasePool := (.node gPool8p103_pool103_part_0104
    gPool8p103_pool103_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0107 : BasePool := (.node gPool8p103_pool103_part_0103
    gPool8p103_pool103_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0108 : BasePool := (.node gPool8p103_pool103_part_0100
    gPool8p103_pool103_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0109 : BasePool := (.leaf ⟨((-1861, -8180, 5452),
    (-8452,
    4165, 3364), (-5020,
    -3980, -7685)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0110 : BasePool := (.leaf ⟨((-6349, -7340, -2432),
    (5932,
    -2605, -7624), (4960,
    -6280, 6005)), 4, 2, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0111 : BasePool := (.node gPool8p103_pool103_part_0109
    gPool8p103_pool103_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0112 : BasePool := (.leaf ⟨((-59, -9988, -580), (-7700,
    -325, 6380),
    (-6388, 484, -7685)), 4, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0113 : BasePool := (.leaf ⟨((-6085, 1708, 7756), (6020,
    -5381, 5908), (5180,
    8260, 2245)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0114 : BasePool := (.node gPool8p103_pool103_part_0112
    gPool8p103_pool103_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0115 : BasePool := (.node gPool8p103_pool103_part_0111
    gPool8p103_pool103_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0116 : BasePool := (.leaf ⟨((-3853, -8320, 4004),
    (2080,
    3445,
    9160), (-8996, 4360, 403)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0117 : BasePool := (.leaf ⟨((8315, -4420, -3380),
    (5356,
    8005, 2708),
    (1508, -4060, 9019)), 2, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0118 : BasePool := (.node gPool8p103_pool103_part_0116
    gPool8p103_pool103_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0119 : BasePool := (.leaf ⟨((6293, 6800, -3776), (2320,
    2995, 9260),
    (7424, -6700, 307)), 2, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0120 : BasePool := (.leaf ⟨((9331, 2020, -2992), (1508,
    -9715, -1856),
    (-3280, 1280, -9365)), 2, 2, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0121 : BasePool := (.node gPool8p103_pool103_part_0119
    gPool8p103_pool103_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0122 : BasePool := (.node gPool8p103_pool103_part_0118
    gPool8p103_pool103_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0123 : BasePool := (.node gPool8p103_pool103_part_0115
    gPool8p103_pool103_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0124 : BasePool := (.node gPool8p103_pool103_part_0108
    gPool8p103_pool103_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0125 : BasePool := (.node gPool8p103_pool103_part_0093
    gPool8p103_pool103_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0126 : BasePool := (.node gPool8p103_pool103_part_0062
    gPool8p103_pool103_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0127 : BasePool := (.leaf ⟨((-3595, 9008, -2456), (560,
    -2419, -9692), (-9320, -3620, 365)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0128 : BasePool := (.leaf ⟨((-3653, -7004, -6140),
    (1004,
    -6853, 7220), (-9260, 2020, 3205)), 1, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0129 : BasePool := (.node gPool8p103_pool103_part_0127
    gPool8p103_pool103_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0130 : BasePool := (.leaf ⟨((1805, -8284, 5312), (9820,
    1165, -1520), (640, 5488, 8341)), 1, 6, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0131 : BasePool := (.leaf ⟨((8645, 2980, 4060), (-2324,
    -4795, 8468), (4468, -8260, -3451)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0132 : BasePool := (.node gPool8p103_pool103_part_0130
    gPool8p103_pool103_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0133 : BasePool := (.node gPool8p103_pool103_part_0129
    gPool8p103_pool103_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0134 : BasePool := (.leaf ⟨((3445, 6080, 7160), (-1504,
    7885, -5972), (-9272, 980, 3629)), 4, 2, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0135 : BasePool := (.leaf ⟨((4525, 3700, 8120), (-5452,
    -6061, 5800), (7064, -7048, -725)), 2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0136 : BasePool := (.node gPool8p103_pool103_part_0134
    gPool8p103_pool103_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0137 : BasePool := (.leaf ⟨((6035, 7652, -2264), (2020,
    -4211, -8848), (-7720, 4880, -4085)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0138 : BasePool := (.leaf ⟨((-5645, 4480, 6940), (6560,
    -2677, 7064), (5020, 8536, -1427)), 1, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0139 : BasePool := (.node gPool8p103_pool103_part_0137
    gPool8p103_pool103_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0140 : BasePool := (.node gPool8p103_pool103_part_0136
    gPool8p103_pool103_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0141 : BasePool := (.node gPool8p103_pool103_part_0133
    gPool8p103_pool103_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0142 : BasePool := (.leaf ⟨((6469, -7580, 892), (5492,
    5435, 6356), (-5300, -3620, 7675)),
    1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0143 : BasePool := (.leaf ⟨((-3661, 7052, 6080), (8180,
    -685, 5720), (4448, 7064, -5515)), 1, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0144 : BasePool := (.node gPool8p103_pool103_part_0142
    gPool8p103_pool103_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0145 : BasePool := (.leaf ⟨((3443, -7876, 5120),
    (-4924,
    -6157, -6160), (8000, -400, -5995)), 1, 1,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0146 : BasePool := (.leaf ⟨((7795, -6140, -1280),
    (6268,
    7699, 1240), (224, -1768, 9845)), 1, 1, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0147 : BasePool := (.node gPool8p103_pool103_part_0145
    gPool8p103_pool103_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0148 : BasePool := (.node gPool8p103_pool103_part_0144
    gPool8p103_pool103_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0149 : BasePool := (.leaf ⟨((8437, 5320, 784), (5320,
    -8045, -2660), (-784, 2660, -9613)),
    1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0150 : BasePool := (.leaf ⟨((4211, -2020, -8848),
    (-7652,
    -6035, -2264), (-4880, 7720, -4085)), 1,
    3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0151 : BasePool := (.node gPool8p103_pool103_part_0149
    gPool8p103_pool103_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0152 : BasePool := (.leaf ⟨((-1555, 9020, 4040), (-836,
    3955, -9152), (-9848, -1760, 139)),
    1, 3, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0153 : BasePool := (.leaf ⟨((8005, 4060, 4420), (2708,
    -9019, 3380), (5356, -1508, -8315)), 1, 4,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0154 : BasePool := (.node gPool8p103_pool103_part_0152
    gPool8p103_pool103_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0155 : BasePool := (.node gPool8p103_pool103_part_0151
    gPool8p103_pool103_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0156 : BasePool := (.node gPool8p103_pool103_part_0148
    gPool8p103_pool103_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0157 : BasePool := (.node gPool8p103_pool103_part_0141
    gPool8p103_pool103_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0158 : BasePool := (.leaf ⟨((5075, 3500, 7880), (-812,
    -8909, 4480),
    (8584, -2912, -4235)), 1, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0159 : BasePool := (.leaf ⟨((5365, 7792, 3256), (-2320,
    5069, -8308),
    (-8120, 3700, 4525)), 1, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0160 : BasePool := (.node gPool8p103_pool103_part_0158
    gPool8p103_pool103_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0161 : BasePool := (.leaf ⟨((-5485, 8072, 2204),
    (-8120,
    -5771, 928),
    (2020, -1280, 9715)), 1, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0162 : BasePool := (.leaf ⟨((2125, 6700, -7120),
    (-9772,
    1229, -1760), (-304,
    7328, 6805)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0163 : BasePool := (.node gPool8p103_pool103_part_0161
    gPool8p103_pool103_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0164 : BasePool := (.node gPool8p103_pool103_part_0160
    gPool8p103_pool103_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0165 : BasePool := (.leaf ⟨((2797, -4904, -8260),
    (-4696,
    -8203,
    3280), (-8380, 2960, -4595)), 2, 1, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0166 : BasePool := (.leaf ⟨((-6733, 944, -7340),
    (-3056,
    8683,
    3920), (6740, 4880, -5555)), 2, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0167 : BasePool := (.node gPool8p103_pool103_part_0165
    gPool8p103_pool103_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0168 : BasePool := (.leaf ⟨((9797, -196, 2020), (-596,
    -9797,
    1940), (1940, -2020, -9605)), 2, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0169 : BasePool := (.leaf ⟨((-2605, -1684, -9512),
    (-9580,
    1715,
    2320), (1240, 9712, -2059)), 2, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0170 : BasePool := (.node gPool8p103_pool103_part_0168
    gPool8p103_pool103_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0171 : BasePool := (.node gPool8p103_pool103_part_0167
    gPool8p103_pool103_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0172 : BasePool := (.node gPool8p103_pool103_part_0164
    gPool8p103_pool103_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0173 : BasePool := (.leaf ⟨((-493, -6824,
    -7300), (-1624, -7157, 6800), (-9860, 1520, -755)), 3, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0174 : BasePool := (.leaf ⟨((-2677, 9640, -64),
    (-9320, -2605, -2540), (-2464, -620, 9677)), 3, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0175 : BasePool := (.node gPool8p103_pool103_part_0173
    gPool8p103_pool103_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0176 : BasePool := (.leaf ⟨((-2197, 8320,
    -5104), (-3520, -5555, -7540), (-9104, 140, 4147)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0177 : BasePool := (.leaf ⟨((-3853, 8320,
    4004), (-2080, 3445, -9160), (-8996, -4360, 403)), 3, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0178 : BasePool := (.node gPool8p103_pool103_part_0176
    gPool8p103_pool103_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0179 : BasePool := (.node gPool8p103_pool103_part_0175
    gPool8p103_pool103_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0180 : BasePool := (.leaf ⟨((1715, 4480, 8780), (9056,
    -4235, 392), (3892, 7880, -4781)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0181 : BasePool := (.leaf ⟨((2605,
    -9640, -620), (5048, 811, 8600), (-8236, -2552, 5075)), 3, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0182 : BasePool := (.node gPool8p103_pool103_part_0180
    gPool8p103_pool103_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0183 : BasePool := (.leaf ⟨((-5299,
    -8468, 560), (7700, -5075, -3880), (3568, -1624, 9205)), 3, 4, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0184 : BasePool := (.leaf ⟨((595, 9716,
    -2312), (-8780, -595, -4760), (-4760, 2312, 8491)), 3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0185 : BasePool := (.node gPool8p103_pool103_part_0183
    gPool8p103_pool103_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0186 : BasePool := (.node gPool8p103_pool103_part_0182
    gPool8p103_pool103_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0187 : BasePool := (.node gPool8p103_pool103_part_0179
    gPool8p103_pool103_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0188 : BasePool := (.node gPool8p103_pool103_part_0172
    gPool8p103_pool103_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0189 : BasePool := (.node gPool8p103_pool103_part_0157
    gPool8p103_pool103_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0190 : BasePool := (.leaf ⟨((5755, 7340, -3620),
    (-4700,
    6587, 5884), (6700, -1684, 7237)), 3, 6,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0191 : BasePool := (.leaf ⟨((-6805, -4640, 5680),
    (-6752,
    6989, -2380), (-2864, -5452, -7885)), 4, 1,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0192 : BasePool := (.node gPool8p103_pool103_part_0190
    gPool8p103_pool103_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0193 : BasePool := (.leaf ⟨((-4165, -9068, 724), (1180,
    251, 9932), (-9020, 4220, 965)), 4, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0194 : BasePool := (.leaf ⟨((595, -7096, 7028), (8680,
    -3115, -3880), (4940, 6328, 5971)), 4, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0195 : BasePool := (.node gPool8p103_pool103_part_0193
    gPool8p103_pool103_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0196 : BasePool := (.node gPool8p103_pool103_part_0192
    gPool8p103_pool103_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0197 : BasePool := (.leaf ⟨((-4205, 8540, 3080), (4060,
    -1267, 9056), (8120, 5056, -2933)), 4, 6,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0198 : BasePool := (.leaf ⟨((-3115, 7880, 5320),
    (-1624,
    5075, -8468), (-9368, -3500, -301)), 2, 3, 21,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0199 : BasePool := (.node gPool8p103_pool103_part_0197
    gPool8p103_pool103_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0200 : BasePool := (.leaf ⟨((2419, -560, -9692),
    (-9008,
    3595, -2456), (3620, 9320, 365)), 1, 3, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0201 : BasePool := (.leaf ⟨((6149, 1732, -7700), (7540,
    1595, 6380), (2332, -9724, -325)), 4, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0202 : BasePool := (.node gPool8p103_pool103_part_0200
    gPool8p103_pool103_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0203 : BasePool := (.node gPool8p103_pool103_part_0199
    gPool8p103_pool103_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0204 : BasePool := (.node gPool8p103_pool103_part_0196
    gPool8p103_pool103_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0205 : BasePool := (.leaf ⟨((-3445, 9272, 1504),
    (-7160,
    -3629, 5972), (6080, 980, 7885)),
    2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0206 : BasePool := (.leaf ⟨((-6989, -5452, -4640),
    (-2380,
    7885, -5680), (6752, -2864, -6805)), 3,
    1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0207 : BasePool := (.node gPool8p103_pool103_part_0205
    gPool8p103_pool103_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0208 : BasePool := (.leaf ⟨((1235, -7316, -6712),
    (-4820,
    -6355, 6040), (-8680, 2488, -4309)),
    3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0209 : BasePool := (.leaf ⟨((5365, 6728, -5104),
    (-4280,
    7379, 5228), (7280, -620, 6835)), 4, 6,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0210 : BasePool := (.node gPool8p103_pool103_part_0208
    gPool8p103_pool103_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0211 : BasePool := (.node gPool8p103_pool103_part_0207
    gPool8p103_pool103_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0212 : BasePool := (.leaf ⟨((3725, -7900, -4880),
    (8228,
    371, 5680), (-4304, -6128,
    6635)), 2, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0213 : BasePool := (.leaf ⟨((9659, 2012, -1660),
    (-1420,
    -1285, -9820), (-2188, 9716,
    -955)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0214 : BasePool := (.node gPool8p103_pool103_part_0212
    gPool8p103_pool103_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0215 : BasePool := (.leaf ⟨((5755, -7340, -3620),
    (4700,
    6587, -5884), (6700,
    1684, 7237)), 1, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0216 : BasePool := (.leaf ⟨((-4435, 8588, -2584),
    (7220,
    1709, -6712), (-5320,
    -4840, -6955)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0217 : BasePool := (.node gPool8p103_pool103_part_0215
    gPool8p103_pool103_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0218 : BasePool := (.node gPool8p103_pool103_part_0214
    gPool8p103_pool103_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0219 : BasePool := (.node gPool8p103_pool103_part_0211
    gPool8p103_pool103_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0220 : BasePool := (.node gPool8p103_pool103_part_0204
    gPool8p103_pool103_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0221 : BasePool := (.leaf ⟨((4165, 7924, 4468),
    (-6020, 6085, -5180), (-6820, -532, 7301)), 1, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0222 : BasePool := (.leaf ⟨((5995, 4480, -6640),
    (-1856, 8845, 4292), (7792, -1340, 6131)), 2, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0223 : BasePool := (.node gPool8p103_pool103_part_0221
    gPool8p103_pool103_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0224 : BasePool := (.leaf ⟨((-5299, 8480, -332),
    (-8032, -4885, 3424), (2740, 2080, 9395)), 2, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0225 : BasePool := (.leaf ⟨((-5125, 2132, -8324),
    (-6500, -7301, 2132), (-5620, 6500, 5125)), 2, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0226 : BasePool := (.node gPool8p103_pool103_part_0224
    gPool8p103_pool103_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0227 : BasePool := (.node gPool8p103_pool103_part_0223
    gPool8p103_pool103_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0228 : BasePool := (.leaf ⟨((-2995,
    8240, -4820), (-6800, -5387, -4984), (-6700, 1784, 7213)), 2, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0229 : BasePool := (.leaf ⟨((661, 9248,
    3760), (9440, -1805, 2780), (3248, 3364, -8845)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0230 : BasePool := (.node gPool8p103_pool103_part_0228
    gPool8p103_pool103_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0231 : BasePool := (.leaf ⟨((2629, -700,
    9628), (-6028, 7675, 2204), (-7540, -6380, 1595)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0232 : BasePool := (.leaf ⟨((2995, -3700, 8800),
    (1420, 9293, 3424), (-9440, 224, 3307)), 3, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0233 : BasePool := (.node gPool8p103_pool103_part_0231
    gPool8p103_pool103_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0234 : BasePool := (.node gPool8p103_pool103_part_0230
    gPool8p103_pool103_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0235 : BasePool := (.node gPool8p103_pool103_part_0227
    gPool8p103_pool103_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0236 : BasePool := (.leaf ⟨((-245, 9656, 2608), (7480,
    -1555, 6460), (6640, 2108, -7181)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0237 : BasePool := (.leaf ⟨((-1715, 7604, -6272),
    (8780,
    -1715, -4480), (-4480, -6272, -6379)), 3, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0238 : BasePool := (.node gPool8p103_pool103_part_0236
    gPool8p103_pool103_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0239 : BasePool := (.leaf ⟨((7483, 3500, -5644),
    (-5180,
    -2245, -8260), (-4156, 9100, 133)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0240 : BasePool := (.leaf ⟨((-2677, 6560, 7064), (4480,
    -5645, 6940), (8536, 5020, -1427)), 1, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0241 : BasePool := (.node gPool8p103_pool103_part_0239
    gPool8p103_pool103_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0242 : BasePool := (.node gPool8p103_pool103_part_0238
    gPool8p103_pool103_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0243 : BasePool := (.leaf ⟨((6971, 3980, -5972),
    (-7172,
    4165, -5596), (260, 8180, 5755)), 2, 2,
    12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0244 : BasePool := (.leaf ⟨((1285, 8708, 4756), (8980,
    1019, -4292), (-4220, 4820, -7685)), 3, 6, 24,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0245 : BasePool := (.node gPool8p103_pool103_part_0243
    gPool8p103_pool103_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0246 : BasePool := (.leaf ⟨((-6005, 2048, 7736),
    (-4640,
    6989, -5452), (-6520, -6860, -3245)), 4, 6,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0247 : BasePool := (.leaf ⟨((-7157, -6800, 1624),
    (1520,
    755, 9860), (-6824, 7300, 493)), 1, 2, 22,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0248 : BasePool := (.node gPool8p103_pool103_part_0246
    gPool8p103_pool103_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0249 : BasePool := (.node gPool8p103_pool103_part_0245
    gPool8p103_pool103_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0250 : BasePool := (.node gPool8p103_pool103_part_0242
    gPool8p103_pool103_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0251 : BasePool := (.node gPool8p103_pool103_part_0235
    gPool8p103_pool103_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0252 : BasePool := (.node gPool8p103_pool103_part_0220
    gPool8p103_pool103_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0253 : BasePool := (.node gPool8p103_pool103_part_0189
    gPool8p103_pool103_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0254 : BasePool := (.node gPool8p103_pool103_part_0126
    gPool8p103_pool103_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0255 : BasePool := (.leaf ⟨((1165, 6944, 7108),
    (-9920, 395, 1240), (580, -7192, 6931)), 3, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0256 : BasePool := (.leaf ⟨((7213, 4984, -4820),
    (-1784,
    -5387, -8240), (-6700, 6800, -2995)), 1, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0257 : BasePool := (.node gPool8p103_pool103_part_0255
    gPool8p103_pool103_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0258 : BasePool := (.leaf ⟨((3539, -6040, 7148),
    (9352, 2005, -2936), (340, 7720, 6355)), 1, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0259 : BasePool := (.leaf ⟨((-4843, 8480, -2176),
    (-4640,
    -4595, -7580), (-7424, -2660, 6157)), 1, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0260 : BasePool := (.node gPool8p103_pool103_part_0258
    gPool8p103_pool103_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0261 : BasePool := (.node gPool8p103_pool103_part_0257
    gPool8p103_pool103_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0262 : BasePool := (.leaf ⟨((-4435, 7220,
    -5320), (-76, -5965, -8032), (-8968, -3520, 2699)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0263 : BasePool := (.leaf ⟨((8467, -5180,
    -1256), (4220, 7955, -4360), (3256, 3160, 8917)), 1, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0264 : BasePool := (.node gPool8p103_pool103_part_0262
    gPool8p103_pool103_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0265 : BasePool := (.leaf ⟨((979, 7340,
    6728), (-6572, 5555, -5104), (-7480, -3920, 5365)), 4, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0266 : BasePool := (.leaf ⟨((1747, 8660, -4696),
    (9580, -2605, -1240), (-2296, -4280, -8747)), 4, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0267 : BasePool := (.node gPool8p103_pool103_part_0265
    gPool8p103_pool103_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0268 : BasePool := (.node gPool8p103_pool103_part_0264
    gPool8p103_pool103_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0269 : BasePool := (.node gPool8p103_pool103_part_0261
    gPool8p103_pool103_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0270 : BasePool := (.leaf ⟨((-2317, -6820, -6944),
    (-6820,
    -3955, 6160), (-6944, 6160, -3733)), 2, 3, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0271 : BasePool := (.leaf ⟨((1939, -2660, 9448),
    (-5852,
    -8045, -1064), (7880, -5320, -3115)), 1, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0272 : BasePool := (.node gPool8p103_pool103_part_0270
    gPool8p103_pool103_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0273 : BasePool := (.leaf ⟨((1595, 9860, -580), (6380,
    -1477, -7564), (-7540, 836, -6523)), 1, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0274 : BasePool := (.leaf ⟨((8051, -4420, -3968),
    (3268,
    -2285, 9176), (-4960, -8680, -395)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0275 : BasePool := (.node gPool8p103_pool103_part_0273
    gPool8p103_pool103_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0276 : BasePool := (.node gPool8p103_pool103_part_0272
    gPool8p103_pool103_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0277 : BasePool := (.leaf ⟨((6835, -5452, 4864), (7220,
    6061, -3352), (-1120, 5800, 8075)), 3, 5, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0278 : BasePool := (.leaf ⟨((-5075, -5656, 6508),
    (-8120,
    5675, -1400), (-2900, -5992, -7469)), 3, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0279 : BasePool := (.node gPool8p103_pool103_part_0277
    gPool8p103_pool103_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0280 : BasePool := (.leaf ⟨((-43, 9160, 4024), (-9880,
    595, -1460), (-1576, -3980, 9043)), 4, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0281 : BasePool := (.leaf ⟨((-3245, -9332, -1576),
    (9460,
    -3149, -832), (280, -1760, 9845)), 2, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0282 : BasePool := (.node gPool8p103_pool103_part_0280
    gPool8p103_pool103_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0283 : BasePool := (.node gPool8p103_pool103_part_0279
    gPool8p103_pool103_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0284 : BasePool := (.node gPool8p103_pool103_part_0276
    gPool8p103_pool103_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0285 : BasePool := (.node gPool8p103_pool103_part_0269
    gPool8p103_pool103_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0286 : BasePool := (.leaf ⟨((-4213, 8800, -2216),
    (1280,
    2995, 9460), (8984, 3700,
    -2387)), 4, 3, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0287 : BasePool := (.leaf ⟨((-6635, 1616, -7312),
    (2320,
    -8845, -4060), (-7120, -4388,
    5491)), 4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0288 : BasePool := (.node gPool8p103_pool103_part_0286
    gPool8p103_pool103_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0289 : BasePool := (.leaf ⟨((-4595, -8848, -836),
    (2960,
    -2411, 9248), (-8380,
    4000, 3725)), 3, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0290 : BasePool := (.leaf ⟨((585, -9954, -822), (-1530,
    -903, 9846), (-9870, -450,
    -1575)), 0, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0291 : BasePool := (.node gPool8p103_pool103_part_0289
    gPool8p103_pool103_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0292 : BasePool := (.node gPool8p103_pool103_part_0288
    gPool8p103_pool103_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0293 : BasePool := (.leaf ⟨((827, 9764, -2020), (2764,
    1723, 9460),
    (9580, -1340, -2555)), 1, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0294 : BasePool := (.leaf ⟨((2059, 7888, 5800), (-8240,
    -1805, 5380), (5288,
    -5884, 6125)), 1, 4, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0295 : BasePool := (.node gPool8p103_pool103_part_0293
    gPool8p103_pool103_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0296 : BasePool := (.leaf ⟨((395, 9920, -1240), (-4960,
    -883, -8644),
    (-8680, 956, 4883)), 1, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0297 : BasePool := (.leaf ⟨((4885, 8032, 3424), (-8480,
    5299, -332), (-2080,
    -2740, 9395)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0298 : BasePool := (.node gPool8p103_pool103_part_0296
    gPool8p103_pool103_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0299 : BasePool := (.node gPool8p103_pool103_part_0295
    gPool8p103_pool103_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0300 : BasePool := (.node gPool8p103_pool103_part_0292
    gPool8p103_pool103_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0301 : BasePool := (.leaf ⟨((-3851, 9160, -1168),
    (-4168,
    -595, 9076), (8240, 3980, 4045)), 2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0302 : BasePool := (.leaf ⟨((8693, -2320, -4376),
    (3760,
    8845,
    2780), (3224, -4060, 8557)), 2, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0303 : BasePool := (.node gPool8p103_pool103_part_0301
    gPool8p103_pool103_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0304 : BasePool := (.leaf ⟨((-2603, -8840, 3896),
    (-2600,
    -3245, -9100), (9304, -3380, -1453)), 2, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0305 : BasePool := (.leaf ⟨((5645, -8240, -580),
    (-7952,
    -5611, 2320), (-2236, -848, -9715)), 3, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0306 : BasePool := (.node gPool8p103_pool103_part_0304
    gPool8p103_pool103_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0307 : BasePool := (.node gPool8p103_pool103_part_0303
    gPool8p103_pool103_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0308 : BasePool := (.leaf ⟨((365, 6520, 7580),
    (6728, -5771, 4640), (7396, 4928, -4595)), 3, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0309 : BasePool := (.leaf ⟨((-2549, -5680, -7832),
    (-4432, 7885, -4276), (8600, 2380, -4525)), 3, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0310 : BasePool := (.node gPool8p103_pool103_part_0308
    gPool8p103_pool103_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0311 : BasePool := (.leaf ⟨((6917, -7220, 356),
    (6460, 6395, 4180), (-3244, -2660, 9083)), 3, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0312 : BasePool := (.leaf ⟨((1555, -9880, -260),
    (-3016,
    -725, 9512), (-9412, -1400, -3091)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0313 : BasePool := (.node gPool8p103_pool103_part_0311
    gPool8p103_pool103_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0314 : BasePool := (.node gPool8p103_pool103_part_0310
    gPool8p103_pool103_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0315 : BasePool := (.node gPool8p103_pool103_part_0307
    gPool8p103_pool103_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0316 : BasePool := (.node gPool8p103_pool103_part_0300
    gPool8p103_pool103_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0317 : BasePool := (.node gPool8p103_pool103_part_0285
    gPool8p103_pool103_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0318 : BasePool := (.leaf ⟨((9611, -1760, -2152),
    (2048,
    -755, 9764), (-1880, -9820, -365)), 3, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0319 : BasePool := (.leaf ⟨((-2555, -4588, -8516),
    (-1340,
    8891, -4388), (9580, 20, -2885)), 3, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0320 : BasePool := (.node gPool8p103_pool103_part_0318
    gPool8p103_pool103_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0321 : BasePool := (.leaf ⟨((139, 9152, 4040), (-1760,
    -3955, 9020), (9848, -836, 1555)), 4, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0322 : BasePool := (.leaf ⟨((307, 9260, 3776), (6700,
    -2995, 6800), (7424, 2320, -6293)), 4, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0323 : BasePool := (.node gPool8p103_pool103_part_0321
    gPool8p103_pool103_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0324 : BasePool := (.node gPool8p103_pool103_part_0320
    gPool8p103_pool103_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0325 : BasePool := (.leaf ⟨((-2285, -4420, -8680),
    (-9724,
    1555, 1768), (568, 8840, -4651)), 4, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0326 : BasePool := (.leaf ⟨((1723, -9820, 836), (620,
    955,
    9940), (-9836, -1660, 773)), 4, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0327 : BasePool := (.node gPool8p103_pool103_part_0325
    gPool8p103_pool103_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0328 : BasePool := (.leaf ⟨((7315, -2020, -6520),
    (-4316,
    6035, -6712), (5288, 7720, 3541)), 4, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0329 : BasePool := (.leaf ⟨((-5261, 7748, -3520),
    (-8260,
    -5645, -80), (-2048, 2864, 9365)), 4, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0330 : BasePool := (.node gPool8p103_pool103_part_0328
    gPool8p103_pool103_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0331 : BasePool := (.node gPool8p103_pool103_part_0327
    gPool8p103_pool103_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0332 : BasePool := (.node gPool8p103_pool103_part_0324
    gPool8p103_pool103_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0333 : BasePool := (.leaf ⟨((-725, 9800, 1880), (-9512,
    -109, -3100), (-3016, -2012, 9325)),
    4, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0334 : BasePool := (.leaf ⟨((5677, -200, -8236), (6520,
    -6005, 4640), (-5036, -8000, -3277)), 2,
    3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0335 : BasePool := (.node gPool8p103_pool103_part_0333
    gPool8p103_pool103_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0336 : BasePool := (.leaf ⟨((-1459, -2912, 9460),
    (6560,
    -7445, -1280), (7412, 6016, 2995)),
    4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0337 : BasePool := (.leaf ⟨((7853, -200, 6196), (-6040,
    2005, 7720), (-1396, -9800, 1453)), 4, 3,
    24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0338 : BasePool := (.node gPool8p103_pool103_part_0336
    gPool8p103_pool103_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0339 : BasePool := (.node gPool8p103_pool103_part_0335
    gPool8p103_pool103_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0340 : BasePool := (.leaf ⟨((8309, 5288, -1760), (3560,
    -2605, 8980), (4288, -8084,
    -4045)), 2, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0341 : BasePool := (.leaf ⟨((-4235, 3616, 8312), (5120,
    8525, -1100), (-7480, 3788,
    -5459)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0342 : BasePool := (.node gPool8p103_pool103_part_0340
    gPool8p103_pool103_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0343 : BasePool := (.leaf ⟨((-9205, -3440, 1880),
    (2768,
    -9101, -3100), (2776,
    -2332, 9325)), 3, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0344 : BasePool := (.leaf ⟨((1715, -8780, -4480),
    (-3892,
    -4781, 7880), (-9056, 392,
    -4235)), 3, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0345 : BasePool := (.node gPool8p103_pool103_part_0343
    gPool8p103_pool103_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0346 : BasePool := (.node gPool8p103_pool103_part_0342
    gPool8p103_pool103_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0347 : BasePool := (.node gPool8p103_pool103_part_0339
    gPool8p103_pool103_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0348 : BasePool := (.node gPool8p103_pool103_part_0332
    gPool8p103_pool103_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0349 : BasePool := (.leaf ⟨((-6931, -4808, -5380),
    (-5800, -725, 8120), (-4292, 8744, -2285)), 3, 1, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0350 : BasePool := (.leaf ⟨((-9101, -3100, -2768),
    (2332, -9325, 2776), (-3440, 1880, 9205)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0351 : BasePool := (.node gPool8p103_pool103_part_0349
    gPool8p103_pool103_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0352 : BasePool := (.leaf ⟨((-5645, 6560,
    -5020), (-5408, -7531, -3760), (-6244, 592, 7795)), 4, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0353 : BasePool := (.leaf ⟨((-5075, -4756,
    -7192), (8620, -2605, -4360), (200, -8408, 5419)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0354 : BasePool := (.node gPool8p103_pool103_part_0352
    gPool8p103_pool103_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0355 : BasePool := (.node gPool8p103_pool103_part_0351
    gPool8p103_pool103_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0356 : BasePool := (.leaf ⟨((-6835, -620, 7280),
    (-3436,
    -8525, -3952), (6448, -5200, 5611)), 3, 3, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0357 : BasePool := (.leaf ⟨((8845, -4640, 580), (4672,
    8821, -680), (-196, 872, 9965)), 1, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0358 : BasePool := (.node gPool8p103_pool103_part_0356
    gPool8p103_pool103_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0359 : BasePool := (.leaf ⟨((1421, 9860, -928), (-5372,
    1555, 8296), (8320, -680, 5515)), 1, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0360 : BasePool := (.leaf ⟨((-4411,
    -7948, 4180), (-4700, -1925, -8620), (7652, -5764, -2885)), 2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0361 : BasePool := (.node gPool8p103_pool103_part_0359
    gPool8p103_pool103_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0362 : BasePool := (.node gPool8p103_pool103_part_0358
    gPool8p103_pool103_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0363 : BasePool := (.node gPool8p103_pool103_part_0355
    gPool8p103_pool103_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0364 : BasePool := (.leaf ⟨((-3541, -6520, 6712),
    (-5288,
    7315, 4316), (-7720, -2020, -6035)), 2, 2, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0365 : BasePool := (.leaf ⟨((-6317, 6280, 4556), (-200,
    -6005, 8000), (7756, 4960, 3917)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0366 : BasePool := (.node gPool8p103_pool103_part_0364
    gPool8p103_pool103_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0367 : BasePool := (.leaf ⟨((2677, 4480, -8536), (6560,
    5645, 5020), (7064, -6940, -1427)), 2, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0368 : BasePool := (.leaf ⟨((-365, 7780, -6280), (5284,
    5485, 6488), (8488, -3080, -4309)), 2, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0369 : BasePool := (.node gPool8p103_pool103_part_0367
    gPool8p103_pool103_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0370 : BasePool := (.node gPool8p103_pool103_part_0366
    gPool8p103_pool103_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0371 : BasePool := (.leaf ⟨((493, -9860, -1624), (7300,
    -755, 6800), (-6824, -1520, 7157)), 2, 3,
    24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0372 : BasePool := (.leaf ⟨((2059, -9640, -1712),
    (-9512,
    -1555, -2684), (2320, 2180, -9485)), 3, 3, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0373 : BasePool := (.node gPool8p103_pool103_part_0371
    gPool8p103_pool103_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0374 : BasePool := (.leaf ⟨((955, -9892, 1156), (9940,
    1019, 508), (-620, 1100, 9925)), 3, 6, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0375 : BasePool := (.leaf ⟨((403, 4004, -9160), (8996,
    3853, 2080), (4360, -8320, -3445)), 4, 1, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0376 : BasePool := (.node gPool8p103_pool103_part_0374
    gPool8p103_pool103_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0377 : BasePool := (.node gPool8p103_pool103_part_0373
    gPool8p103_pool103_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0378 : BasePool := (.node gPool8p103_pool103_part_0370
    gPool8p103_pool103_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0379 : BasePool := (.node gPool8p103_pool103_part_0363
    gPool8p103_pool103_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0380 : BasePool := (.node gPool8p103_pool103_part_0348
    gPool8p103_pool103_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0381 : BasePool := (.node gPool8p103_pool103_part_0317
    gPool8p103_pool103_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0382 : BasePool := (.leaf ⟨((1747, 5804, -7960), (1004,
    -8147, -5720), (-9800, 200, -2005)), 4, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0383 : BasePool := (.leaf ⟨((3205, 9260, -2020),
    (-5212,
    -59,
    -8540), (-7916, 3788, 4805)), 4, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0384 : BasePool := (.node gPool8p103_pool103_part_0382
    gPool8p103_pool103_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0385 : BasePool := (.leaf ⟨((1555, -8380, 5240), (2180,
    -4883, -8456), (9640, 2456, 1067)), 4, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0386 : BasePool := (.leaf ⟨((389, 1652, 9860), (-8380,
    5435,
    -580), (-5452, -8236, 1595)), 1, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0387 : BasePool := (.node gPool8p103_pool103_part_0385
    gPool8p103_pool103_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0388 : BasePool := (.node gPool8p103_pool103_part_0384
    gPool8p103_pool103_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0389 : BasePool := (.leaf ⟨((-5611, 7952, -2320),
    (8240, 5645, -580), (848, -2236, -9715)), 1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0390 : BasePool := (.leaf ⟨((-6635, -7120, 2320),
    (7312,
    -5491, 4060), (-1616, 4388, 8845)), 3, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0391 : BasePool := (.node gPool8p103_pool103_part_0389
    gPool8p103_pool103_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0392 : BasePool := (.leaf ⟨((-8581, -3940, 3308),
    (2092,
    3205, 9244), (-4700, 8620, -1925)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0393 : BasePool := (.leaf ⟨((-3205, -9460, -580),
    (7172,
    -2821,
    6380), (-6196, 1628, 7685)), 1, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0394 : BasePool := (.node gPool8p103_pool103_part_0392
    gPool8p103_pool103_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0395 : BasePool := (.node gPool8p103_pool103_part_0391
    gPool8p103_pool103_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0396 : BasePool := (.node gPool8p103_pool103_part_0388
    gPool8p103_pool103_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0397 : BasePool := (.leaf ⟨((-5573, -1100,
    8236), (4420, 8005, 4060), (-7036, 5900, -3973)), 1, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0398 : BasePool := (.leaf ⟨((-5243, 7780, -3476),
    (-3700, -5755, -7300), (-7676, -2540, 5893)), 1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0399 : BasePool := (.node gPool8p103_pool103_part_0397
    gPool8p103_pool103_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0400 : BasePool := (.leaf ⟨((-3115, 1880,
    9320), (4616, -8275, 3212), (8312, 5300, 1709)), 1, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0401 : BasePool := (.leaf ⟨((8467, -1256, -5180),
    (3256, 8917, 3160), (4220, -4360, 7955)), 1, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0402 : BasePool := (.node gPool8p103_pool103_part_0400
    gPool8p103_pool103_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0403 : BasePool := (.node gPool8p103_pool103_part_0399
    gPool8p103_pool103_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0404 : BasePool := (.leaf ⟨((1555, 8644,
    4792), (-8380, 3725, -4000), (-5240, -3392, 7819)), 1, 5, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0405 : BasePool := (.leaf ⟨((-6667, -7400,
    944), (4760, -3245, 8180), (-5744, 5900, 5683)), 3, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0406 : BasePool := (.node gPool8p103_pool103_part_0404
    gPool8p103_pool103_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0407 : BasePool := (.leaf ⟨((5677, -8236,
    -200), (5036, 3277, 8000), (-6520, -4640, 6005)), 3, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0408 : BasePool := (.leaf ⟨((3245, 3592, 8756),
    (4760, 7381, -4792), (-8180, 5720, 685)), 3, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0409 : BasePool := (.node gPool8p103_pool103_part_0407
    gPool8p103_pool103_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0410 : BasePool := (.node gPool8p103_pool103_part_0406
    gPool8p103_pool103_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0411 : BasePool := (.node gPool8p103_pool103_part_0403
    gPool8p103_pool103_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0412 : BasePool := (.node gPool8p103_pool103_part_0396
    gPool8p103_pool103_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0413 : BasePool := (.leaf ⟨((-3955, -4004, -8272),
    (6820,
    -7315, 280), (-6160, -5528, 5621)), 3, 5, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0414 : BasePool := (.leaf ⟨((1067, -3256, -9400),
    (-9944,
    -83, -1100), (280, 9460, -3245)), 1, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0415 : BasePool := (.node gPool8p103_pool103_part_0413
    gPool8p103_pool103_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0416 : BasePool := (.leaf ⟨((187, -2380, -9716),
    (-1540,
    9595, -2380), (9884, 1540, -187)), 3, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0417 : BasePool := (.leaf ⟨((-5243, -3700, -7676),
    (7780,
    -5755, -2540), (-3476, -7300, 5893)), 3, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0418 : BasePool := (.node gPool8p103_pool103_part_0416
    gPool8p103_pool103_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0419 : BasePool := (.node gPool8p103_pool103_part_0415
    gPool8p103_pool103_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0420 : BasePool := (.leaf ⟨((-43, -9976, -760), (7976,
    -493, 6020), (-6040, -580, 7955)), 1, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0421 : BasePool := (.leaf ⟨((-8051, -4960, 3268),
    (3968,
    -395, 9176), (-4420, 8680, 2285)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0422 : BasePool := (.node gPool8p103_pool103_part_0420
    gPool8p103_pool103_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0423 : BasePool := (.leaf ⟨((8555, -4880, 1760),
    (-2320,
    -563, 9716), (-4640, -8716, -1613)), 3, 5, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0424 : BasePool := (.leaf ⟨((9211, 3700, 1252), (-3748,
    9275, 164), (-1100, -620, 9925)), 1, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0425 : BasePool := (.node gPool8p103_pool103_part_0423
    gPool8p103_pool103_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0426 : BasePool := (.node gPool8p103_pool103_part_0422
    gPool8p103_pool103_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0427 : BasePool := (.node gPool8p103_pool103_part_0419
    gPool8p103_pool103_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0428 : BasePool := (.leaf ⟨((-5125, -6500, -5620),
    (8588,
    -4091, -3100), (-284, -6412,
    7675)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0429 : BasePool := (.leaf ⟨((-5683, -944, -8180),
    (5744,
    6667, -4760), (5900, -7400,
    -3245)), 4, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0430 : BasePool := (.node gPool8p103_pool103_part_0428
    gPool8p103_pool103_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0431 : BasePool := (.leaf ⟨((563, -9716, 2320), (-8716,
    -1613, -4640), (4880,
    -1760, -8555)), 4, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0432 : BasePool := (.leaf ⟨((3445, 4040, 8480), (3832,
    -8851, 2660), (8576, 2332,
    -4595)), 4, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0433 : BasePool := (.node gPool8p103_pool103_part_0431
    gPool8p103_pool103_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0434 : BasePool := (.node gPool8p103_pool103_part_0430
    gPool8p103_pool103_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0435 : BasePool := (.leaf ⟨((-3323, 8260, 4564), (140,
    -4795, 8780),
    (9436, 2980, 1477)), 1, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0436 : BasePool := (.leaf ⟨((8045, -5852, 1064),
    (-2660,
    -1939, 9448), (-5320,
    -7880, -3115)), 3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0437 : BasePool := (.node gPool8p103_pool103_part_0435
    gPool8p103_pool103_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0438 : BasePool := (.leaf ⟨((-245, -9544, 2992), (4280,
    2605, 8660), (-9040,
    1492, 4019)), 3, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0439 : BasePool := (.leaf ⟨((2995, 8240, 4820), (-4528,
    -3221, 8320), (8404, -4672,
    2765)), 4, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0440 : BasePool := (.node gPool8p103_pool103_part_0438
    gPool8p103_pool103_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0441 : BasePool := (.node gPool8p103_pool103_part_0437
    gPool8p103_pool103_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0442 : BasePool := (.node gPool8p103_pool103_part_0434
    gPool8p103_pool103_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0443 : BasePool := (.node gPool8p103_pool103_part_0427
    gPool8p103_pool103_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0444 : BasePool := (.node gPool8p103_pool103_part_0412
    gPool8p103_pool103_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0445 : BasePool := (.leaf ⟨((2771, 9272, 2540),
    (1880, -3115, 9320), (9428, -2104, -2605)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0446 : BasePool := (.leaf ⟨((-9205, -3440, 1880),
    (-3440, 4787, -8084), (1880, -8084, -5587)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0447 : BasePool := (.node gPool8p103_pool103_part_0445
    gPool8p103_pool103_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0448 : BasePool := (.leaf ⟨((-755, -4220,
    9040), (4484, 7955, 4088), (-8912, 4360, 1291)), 1, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0449 : BasePool := (.leaf ⟨((3245, -9460, -280),
    (-9332, -3149, -1760), (1576, 832, -9845)), 1, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0450 : BasePool := (.node gPool8p103_pool103_part_0448
    gPool8p103_pool103_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0451 : BasePool := (.node gPool8p103_pool103_part_0447
    gPool8p103_pool103_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0452 : BasePool := (.leaf ⟨((2885,
    9404, 1828), (20, -1915, 9820), (9580, -2828, -571)), 2, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0453 : BasePool := (.leaf ⟨((6035, 4316,
    6712), (2020, 7315, -6520), (-7720, 5288, 3541)), 2, 6, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0454 : BasePool := (.node gPool8p103_pool103_part_0452
    gPool8p103_pool103_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0455 : BasePool := (.leaf ⟨((-7379,
    -3028, 6040), (-6700, 2125, -7120), (872, -9296, -3595)), 3, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0456 : BasePool := (.leaf ⟨((5365,
    -7792, 3256), (2320, 5069, 8308), (-8120, -3700, 4525)), 3, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0457 : BasePool := (.node gPool8p103_pool103_part_0455
    gPool8p103_pool103_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0458 : BasePool := (.node gPool8p103_pool103_part_0454
    gPool8p103_pool103_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0459 : BasePool := (.node gPool8p103_pool103_part_0451
    gPool8p103_pool103_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0460 : BasePool := (.leaf ⟨((-4781, -3892, 7880),
    (-8780,
    1715, -4480), (392, -9056, -4235)), 4, 4, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0461 : BasePool := (.leaf ⟨((-8819, -4708, -400),
    (-3940,
    7795, -4880), (2608, -4144, -8725)), 4, 4, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0462 : BasePool := (.node gPool8p103_pool103_part_0460
    gPool8p103_pool103_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0463 : BasePool := (.leaf ⟨((-3461, 7748, 5300), (7340,
    5755, -3620), (-5852, 2636, -7675)), 4, 4,
    21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0464 : BasePool := (.leaf ⟨((-4805, 7916, 3788),
    (-2020,
    3205, -9260), (-8540, -5212, 59)), 4, 5, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0465 : BasePool := (.node gPool8p103_pool103_part_0463
    gPool8p103_pool103_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0466 : BasePool := (.node gPool8p103_pool103_part_0462
    gPool8p103_pool103_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0467 : BasePool := (.leaf ⟨((-9205, -3440, -1880),
    (-3440,
    4787, 8084), (-1880, 8084,
    -5587)), 4, 6, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0468 : BasePool := (.leaf ⟨((365, -8488, -5284), (6280,
    4309, -6488), (7780, -3080,
    5485)), 1, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0469 : BasePool := (.node gPool8p103_pool103_part_0467
    gPool8p103_pool103_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0470 : BasePool := (.leaf ⟨((3205, -7916, 5212), (2020,
    -4805, -8540), (9260, 3788,
    59)), 1, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0471 : BasePool := (.leaf ⟨((2059, 2320, -9512), (9712,
    -1715, 1684), (-1240, -9580, -2605)),
    1, 3, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0472 : BasePool := (.node gPool8p103_pool103_part_0470
    gPool8p103_pool103_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0473 : BasePool := (.node gPool8p103_pool103_part_0469
    gPool8p103_pool103_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0474 : BasePool := (.node gPool8p103_pool103_part_0466
    gPool8p103_pool103_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0475 : BasePool := (.node gPool8p103_pool103_part_0459
    gPool8p103_pool103_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0476 : BasePool := (.leaf ⟨((-2317, -6944, -6820),
    (6944,
    3733,
    -6160), (6820, -6160, 3955)), 3, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0477 : BasePool := (.leaf ⟨((109, 9800, 2012), (-9512,
    725, -3016),
    (-3100, -1880, 9325)), 4, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0478 : BasePool := (.node gPool8p103_pool103_part_0476
    gPool8p103_pool103_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0479 : BasePool := (.leaf ⟨((-9595, -980, -2660),
    (-196,
    9595,
    -2828), (2828, -2660, -9221)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0480 : BasePool := (.leaf ⟨((-5435, -7580, -3620),
    (4564,
    955,
    -8852), (7052, -6460, 2939)), 1, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0481 : BasePool := (.node gPool8p103_pool103_part_0479
    gPool8p103_pool103_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0482 : BasePool := (.node gPool8p103_pool103_part_0478
    gPool8p103_pool103_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0483 : BasePool := (.leaf ⟨((7795, 4708, 4144),
    (-3940, 8819, -2608), (-4880, 400, 8725)), 1, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0484 : BasePool := (.leaf ⟨((3917, 4556, -8000),
    (-7756,
    6317, -200), (4960, 6280, 6005)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0485 : BasePool := (.node gPool8p103_pool103_part_0483
    gPool8p103_pool103_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0486 : BasePool := (.leaf ⟨((1715, -4480, -8780),
    (-9056,
    -4235, 392), (-3892, 7880, -4781)), 2, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0487 : BasePool := (.leaf ⟨((4147, -6380, -6496),
    (-1940,
    6355, -7480), (8896, 4360, 1397)), 2, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0488 : BasePool := (.node gPool8p103_pool103_part_0486
    gPool8p103_pool103_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0489 : BasePool := (.node gPool8p103_pool103_part_0485
    gPool8p103_pool103_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0490 : BasePool := (.node gPool8p103_pool103_part_0482
    gPool8p103_pool103_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0491 : BasePool := (.leaf ⟨((7163,
    -4060, -5684), (980, 8645, -4940), (6916, 2980, 6587)), 2, 3, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0492 : BasePool := (.leaf ⟨((-1459, 2912,
    9460), (-6560, -7445, 1280), (7412, -6016, 2995)), 2, 4, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0493 : BasePool := (.node gPool8p103_pool103_part_0491
    gPool8p103_pool103_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0494 : BasePool := (.leaf ⟨((245,
    -8848, -4664), (-5840, 3661, -7252), (8120, 2900, -5075)), 2, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0495 : BasePool := (.leaf ⟨((-1165,
    6416, 7588), (-1520, 7435, -6520), (-9820, -1912, 109)), 2, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0496 : BasePool := (.node gPool8p103_pool103_part_0494
    gPool8p103_pool103_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0497 : BasePool := (.node gPool8p103_pool103_part_0493
    gPool8p103_pool103_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0498 : BasePool := (.leaf ⟨((4165, -6356, -6508),
    (-6820,
    2555, -6860), (6020, 7292, -3269)), 2, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0499 : BasePool := (.leaf ⟨((1723, -2764, -9460),
    (-9764,
    827, -2020), (1340, 9580, -2555)), 4, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0500 : BasePool := (.node gPool8p103_pool103_part_0498
    gPool8p103_pool103_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0501 : BasePool := (.leaf ⟨((2005, -6040, -7720),
    (-9352,
    -3539, 340), (-2936, 7148, -6355)), 4, 4, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0502 : BasePool := (.leaf ⟨((1555, -8644, -4792),
    (8380,
    3725, -4000), (5240, -3392, 7819)), 4, 5, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0503 : BasePool := (.node gPool8p103_pool103_part_0501
    gPool8p103_pool103_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0504 : BasePool := (.node gPool8p103_pool103_part_0500
    gPool8p103_pool103_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0505 : BasePool := (.node gPool8p103_pool103_part_0497
    gPool8p103_pool103_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0506 : BasePool := (.node gPool8p103_pool103_part_0490
    gPool8p103_pool103_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0507 : BasePool := (.node gPool8p103_pool103_part_0475
    gPool8p103_pool103_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0508 : BasePool := (.node gPool8p103_pool103_part_0444
    gPool8p103_pool103_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0509 : BasePool := (.node gPool8p103_pool103_part_0381
    gPool8p103_pool103_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p103_pool103_part_0510 : BasePool := (.node gPool8p103_pool103_part_0254
    gPool8p103_pool103_part_0509)

/-- Generated certificate root. -/
noncomputable def pool103 : BasePool := gPool8p103_pool103_part_0510

theorem pool103_ok : poolValid 23 29 dirs23 dirs29 pool103 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
