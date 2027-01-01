/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p70 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool70` for the quad geo pool8p70 case. -/
noncomputable abbrev gPool8p70_pool70_part_0000 : BasePool := (.leaf ⟨((3323, -9436, -140), (-4564,
    -1477, -8780), (8260, 2980, -4795)), 2, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0001 : BasePool := (.leaf ⟨((3629, 980, -9272), (5972,
    -7885,
    1504), (-7160, -6080, -3445)), 2, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0002 : BasePool := (.node gPool8p70_pool70_part_0000
    gPool8p70_pool70_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0003 : BasePool := (.leaf ⟨((8339, -1400, 5348), (3752,
    -5675, -7336), (4060, 8120, -4205)), 3, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0004 : BasePool := (.leaf ⟨((-955, -5468, 8324), (6860,
    5701,
    4532), (-7220, 6140, 3205)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0005 : BasePool := (.node gPool8p70_pool70_part_0003
    gPool8p70_pool70_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0006 : BasePool := (.node gPool8p70_pool70_part_0002
    gPool8p70_pool70_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0007 : BasePool := (.leaf ⟨((3661, 5840, -7252),
    (8848, 245, 4664), (2900, -8120, -5075)), 4, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0008 : BasePool := (.leaf ⟨((-7693, 4420, 4624), (4420,
    -1555, 8840), (4624, 8840, -757)), 4, 3, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0009 : BasePool := (.node gPool8p70_pool70_part_0007
    gPool8p70_pool70_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0010 : BasePool := (.leaf ⟨((-3595, -6040, 7120),
    (7960, 2005, 5720), (-4880, 7720, 4085)), 2, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0011 : BasePool := (.leaf ⟨((5655, -7830, 2610), (-3510,
    -5145, -7830), (7470, 3510, -5655)), 0, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0012 : BasePool := (.node gPool8p70_pool70_part_0010
    gPool8p70_pool70_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0013 : BasePool := (.node gPool8p70_pool70_part_0009
    gPool8p70_pool70_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0014 : BasePool := (.node gPool8p70_pool70_part_0006
    gPool8p70_pool70_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0015 : BasePool := (.leaf ⟨((-6201,
    7218, -3090), (6282, 2199, -7470), (-4710, -6570, -5895)), 0, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0016 : BasePool := (.leaf ⟨((3595, 3440,
    -8680), (560, 9205, 3880), (9320, -1880, 3115)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0017 : BasePool := (.node gPool8p70_pool70_part_0015
    gPool8p70_pool70_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0018 : BasePool := (.leaf ⟨((3277, -8236,
    4640), (9164, 3973, 580), (-2320, 4060, 8845)), 4, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0019 : BasePool := (.leaf ⟨((-2605, 7340, -6280),
    (2540, -5755, -7780), (-9320, -3620, -365)), 1, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0020 : BasePool := (.node gPool8p70_pool70_part_0018
    gPool8p70_pool70_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0021 : BasePool := (.node gPool8p70_pool70_part_0017
    gPool8p70_pool70_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0022 : BasePool := (.leaf ⟨((-9605,
    -2780, 340), (-2020, 6035, -7720), (1940, -7480, -6355)), 1, 0, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0023 : BasePool := (.leaf ⟨((7405, 6460,
    -1880), (1660, 955, 9820), (6520, -7580, -365)), 1, 0, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0024 : BasePool := (.node gPool8p70_pool70_part_0022
    gPool8p70_pool70_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0025 : BasePool := (.leaf ⟨((-9355, 440,
    3520), (-440, -9995, 80), (3520, -80, 9365)), 2, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0026 : BasePool := (.leaf ⟨((-1959, -9162, 3510),
    (162, -3609, -9330), (9810, -1770, 855)), 0, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0027 : BasePool := (.node gPool8p70_pool70_part_0025
    gPool8p70_pool70_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0028 : BasePool := (.node gPool8p70_pool70_part_0024
    gPool8p70_pool70_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0029 : BasePool := (.node gPool8p70_pool70_part_0021
    gPool8p70_pool70_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0030 : BasePool := (.node gPool8p70_pool70_part_0014
    gPool8p70_pool70_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0031 : BasePool := (.leaf ⟨((2439, 9450, 2202), (-6030,
    3255, -7290), (-7602, 450, 6489)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0032 : BasePool := (.leaf ⟨((-2295, 7830, -5790), (-8910,
    -4089, -1998), (-3930, 4698, 7911)), 0, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0033 : BasePool := (.node gPool8p70_pool70_part_0031
    gPool8p70_pool70_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0034 : BasePool := (.leaf ⟨((8275, -5300, -1880), (-3532,
    -7501, 5600), (-4376, -3968, -8075)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0035 : BasePool := (.leaf ⟨((-3323, 1036, -9380), (8764,
    4027, -2660), (3500, -9100, -2245)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0036 : BasePool := (.node gPool8p70_pool70_part_0034
    gPool8p70_pool70_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0037 : BasePool := (.node gPool8p70_pool70_part_0033
    gPool8p70_pool70_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0038 : BasePool := (.leaf ⟨((-2605, -8980, 3560), (-8084,
    4045, 4288), (-5288, -1760, -8309)), 1,
    2, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0039 : BasePool := (.leaf ⟨((-2933, 5056, 8120), (-9056,
    1267, -4060), (-3080, -8540, 4205)), 2, 1,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0040 : BasePool := (.node gPool8p70_pool70_part_0038
    gPool8p70_pool70_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0041 : BasePool := (.leaf ⟨((-7493, -6524, -1180), (6124,
    -7493, 2540), (-2540, 1180, 9605)), 2,
    1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0042 : BasePool := (.leaf ⟨((571, -2828, -9580), (-9820,
    -1915, -20), (-1828, 9404, -2885)), 2, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0043 : BasePool := (.node gPool8p70_pool70_part_0041
    gPool8p70_pool70_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0044 : BasePool := (.node gPool8p70_pool70_part_0040
    gPool8p70_pool70_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0045 : BasePool := (.node gPool8p70_pool70_part_0037
    gPool8p70_pool70_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0046 : BasePool := (.leaf ⟨((-1165, 9920, 580), (8768,
    1301,
    -4640), (-4676, -32,
    -8845)), 2, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0047 : BasePool := (.leaf ⟨((5069, -7792, 3700), (2320,
    5365, 8120), (-8308, -3256, 4525)),
    2, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0048 : BasePool := (.node gPool8p70_pool70_part_0046
    gPool8p70_pool70_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0049 : BasePool := (.leaf ⟨((7163, 1316, -6860), (5684,
    4613, 6820), (4060, -8780, 2555)),
    2, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0050 : BasePool := (.leaf ⟨((955, -2188, -9716), (1660,
    9659, -2012), (9820, -1420, 1285)), 3, 6,
    3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0051 : BasePool := (.node gPool8p70_pool70_part_0049
    gPool8p70_pool70_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0052 : BasePool := (.node gPool8p70_pool70_part_0048
    gPool8p70_pool70_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0053 : BasePool := (.leaf ⟨((-4915, -7220, -4880),
    (-4148,
    -2989, 8600), (-7664, 6248,
    -1525)), 4, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0054 : BasePool := (.leaf ⟨((8557, 3224, -4060), (-4376,
    8693, -2320), (2780, 3760,
    8845)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0055 : BasePool := (.node gPool8p70_pool70_part_0053
    gPool8p70_pool70_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0056 : BasePool := (.leaf ⟨((-493, 9860, -1624), (580,
    -1595, -9860), (-9976, -580,
    -493)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0057 : BasePool := (.leaf ⟨((-153, 7470, -6654), (9846,
    -1065, -1422), (-1770, -6570,
    -7335)), 0, 2, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0058 : BasePool := (.node gPool8p70_pool70_part_0056
    gPool8p70_pool70_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0059 : BasePool := (.node gPool8p70_pool70_part_0055
    gPool8p70_pool70_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0060 : BasePool := (.node gPool8p70_pool70_part_0052
    gPool8p70_pool70_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0061 : BasePool := (.node gPool8p70_pool70_part_0045
    gPool8p70_pool70_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0062 : BasePool := (.node gPool8p70_pool70_part_0030
    gPool8p70_pool70_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0063 : BasePool := (.leaf ⟨((-4455, 8190, -3630),
    (930, 4455, 8910), (8910, 3630, -2745)), 0, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0064 : BasePool := (.leaf ⟨((-1065, 9054, -4122), (-6570,
    -3753, -6546), (-7470, 2010, 6345)), 0, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0065 : BasePool := (.node gPool8p70_pool70_part_0063
    gPool8p70_pool70_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0066 : BasePool := (.leaf ⟨((-59, 6388, -7700), (580,
    -7685, -6380), (-9988, -484, -325)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0067 : BasePool := (.leaf ⟨((-3923, -7064, 5900), (6136,
    2773, 7400), (-6860, 6520, 3245)), 2, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0068 : BasePool := (.node gPool8p70_pool70_part_0066
    gPool8p70_pool70_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0069 : BasePool := (.node gPool8p70_pool70_part_0065
    gPool8p70_pool70_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0070 : BasePool := (.leaf ⟨((2675, -8000,
    -5380), (9472, 3221, -80), (1796, -5072, 8435)), 3, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0071 : BasePool := (.leaf ⟨((4205, -4060, -8120),
    (8932, 3451, 2900), (1624, -8468, 5075)), 2, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0072 : BasePool := (.node gPool8p70_pool70_part_0070
    gPool8p70_pool70_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0073 : BasePool := (.leaf ⟨((-2005, 200, -9800),
    (6040, -7853, -1396), (-7720, -6196, 1453)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0074 : BasePool := (.leaf ⟨((-5365, -2320, -8120),
    (-7888, -2059, 5800), (-3016, 9512, -725)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0075 : BasePool := (.node gPool8p70_pool70_part_0073
    gPool8p70_pool70_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0076 : BasePool := (.node gPool8p70_pool70_part_0072
    gPool8p70_pool70_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0077 : BasePool := (.node gPool8p70_pool70_part_0069
    gPool8p70_pool70_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0078 : BasePool := (.leaf ⟨((2185, -6670, -7130), (3634,
    7337, -5750), (9062, -1334, 4025)), 3, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0079 : BasePool := (.leaf ⟨((-6125, 7880, -700), (-5800,
    -5075, -6380), (-5380, -3500, 7675)), 4, 0, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0080 : BasePool := (.node gPool8p70_pool70_part_0078
    gPool8p70_pool70_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0081 : BasePool := (.leaf ⟨((-5075, 8120, -2900), (7016,
    5845, 4088), (5012, 40, -8659)), 3, 2, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0082 : BasePool := (.leaf ⟨((-4597, -1904, 8680), (7504,
    4403, 4940), (-4760, 8780, -595)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0083 : BasePool := (.node gPool8p70_pool70_part_0081
    gPool8p70_pool70_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0084 : BasePool := (.node gPool8p70_pool70_part_0080
    gPool8p70_pool70_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0085 : BasePool := (.leaf ⟨((1709, -8312, -5300), (-9320,
    -3115, 1880), (-3212, 4616, -8275)), 4, 4, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0086 : BasePool := (.leaf ⟨((7337, 1334, -6670), (-5750,
    -4025, -7130), (-3634, 9062, -2185)), 1, 4, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0087 : BasePool := (.node gPool8p70_pool70_part_0085
    gPool8p70_pool70_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0088 : BasePool := (.leaf ⟨((-7977, -4914, 3510), (3510,
    -8505, -3930), (4914, -1902, 8505)), 0, 4,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0089 : BasePool := (.leaf ⟨((8555, 4640, -2320), (4192,
    -8819, -2180), (-3056, 892, -9485)), 1, 1, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0090 : BasePool := (.node gPool8p70_pool70_part_0088
    gPool8p70_pool70_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0091 : BasePool := (.node gPool8p70_pool70_part_0087
    gPool8p70_pool70_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0092 : BasePool := (.node gPool8p70_pool70_part_0084
    gPool8p70_pool70_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0093 : BasePool := (.node gPool8p70_pool70_part_0077
    gPool8p70_pool70_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0094 : BasePool := (.leaf ⟨((-1133, 9820, -1544), (2780,
    1805, 9440), (9544,
    640, -2933)), 1, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0095 : BasePool := (.leaf ⟨((4147, 8980, 1504), (6380,
    -4045, 6560), (6496, -1760,
    -7403)), 1, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0096 : BasePool := (.node gPool8p70_pool70_part_0094
    gPool8p70_pool70_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0097 : BasePool := (.leaf ⟨((4027, -2660, 8764), (-9100,
    -2245, 3500), (1036,
    -9380, -3323)), 1, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0098 : BasePool := (.leaf ⟨((-5491, 3920, 7388), (-7888,
    -5365, -3016), (2780,
    -7480, 6035)), 1, 3, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0099 : BasePool := (.node gPool8p70_pool70_part_0097
    gPool8p70_pool70_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0100 : BasePool := (.node gPool8p70_pool70_part_0096
    gPool8p70_pool70_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0101 : BasePool := (.leaf ⟨((-6931, -5380, 4808), (-4292,
    -2285,
    -8744), (5800, -8120, -725)), 1, 3, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0102 : BasePool := (.leaf ⟨((-4795, -2572, 8396), (6940,
    -6971,
    1828), (5380, 6700, 5125)), 1, 6, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0103 : BasePool := (.node gPool8p70_pool70_part_0101
    gPool8p70_pool70_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0104 : BasePool := (.leaf ⟨((5203, 6860, -5096), (-6860,
    -205,
    -7280), (-5096, 7280, 4597)), 3, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0105 : BasePool := (.leaf ⟨((1723, 620, -9836), (-9820,
    955,
    -1660),
    (836, 9940, 773)), 3, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0106 : BasePool := (.node gPool8p70_pool70_part_0104
    gPool8p70_pool70_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0107 : BasePool := (.node gPool8p70_pool70_part_0103
    gPool8p70_pool70_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0108 : BasePool := (.node gPool8p70_pool70_part_0100
    gPool8p70_pool70_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0109 : BasePool := (.leaf ⟨((-6061, 7540, 2552), (7948,
    5555, 2464), (440, 3520, -9355)), 3, 2, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0110 : BasePool := (.leaf ⟨((-4165, -8780, -2380), (4156,
    -4165,
    8092), (-8092, 2380, 5381)), 3, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0111 : BasePool := (.node gPool8p70_pool70_part_0109
    gPool8p70_pool70_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0112 : BasePool := (.leaf ⟨((5515, 4448, -7064), (-6080,
    -3661, -7052), (-5720, 8180, 685)), 3, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0113 : BasePool := (.leaf ⟨((-1459, -6560, -7412), (2912,
    -7445, 6016), (-9460, -1280, 2995)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0114 : BasePool := (.node gPool8p70_pool70_part_0112
    gPool8p70_pool70_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0115 : BasePool := (.node gPool8p70_pool70_part_0111
    gPool8p70_pool70_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0116 : BasePool := (.leaf ⟨((-8627, 1420,
    4864), (3980, -4045, 8240), (3136, 9040, 2923)), 1, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0117 : BasePool := (.leaf ⟨((2245, -2660, 9380),
    (-812, 9541, 2900), (-9716, -1412, 1925)), 2, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0118 : BasePool := (.node gPool8p70_pool70_part_0116
    gPool8p70_pool70_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0119 : BasePool := (.leaf ⟨((-9595, 2660, -980),
    (-980, 133, 9956), (2660, 9644, 133)), 2, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0120 : BasePool := (.leaf ⟨((571, -9580, 2828), (-1828,
    -2885, -9404), (9820, 20, -1915)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0121 : BasePool := (.node gPool8p70_pool70_part_0119
    gPool8p70_pool70_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0122 : BasePool := (.node gPool8p70_pool70_part_0118
    gPool8p70_pool70_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0123 : BasePool := (.node gPool8p70_pool70_part_0115
    gPool8p70_pool70_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0124 : BasePool := (.node gPool8p70_pool70_part_0108
    gPool8p70_pool70_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0125 : BasePool := (.node gPool8p70_pool70_part_0093
    gPool8p70_pool70_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0126 : BasePool := (.node gPool8p70_pool70_part_0062
    gPool8p70_pool70_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0127 : BasePool := (.leaf ⟨((-307, -76, 10000), (-4276,
    -9043, -200), (9040, -4280, 245)), 2, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0128 : BasePool := (.leaf ⟨((-4235, 4480, 7880), (2912,
    8909, -3500), (-8584, 812, -5075)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0129 : BasePool := (.node gPool8p70_pool70_part_0127
    gPool8p70_pool70_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0130 : BasePool := (.leaf ⟨((2605, 2540, 9320), (-9428,
    2771, 1880), (-2104, -9272, 3115)), 4, 1, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0131 : BasePool := (.leaf ⟨((7955, -6020, -760), (5180,
    6085, 6020), (-3160, -5180, 7955)), 3, 0, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0132 : BasePool := (.node gPool8p70_pool70_part_0130
    gPool8p70_pool70_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0133 : BasePool := (.node gPool8p70_pool70_part_0129
    gPool8p70_pool70_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0134 : BasePool := (.leaf ⟨((-395, 1240, -9920), (-7192,
    -6931, -580), (-6944, 7108, 1165)), 1, 1, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0135 : BasePool := (.leaf ⟨((-3475, 4700, 8120), (-5468,
    -8051, 2320), (7624, -3632, 5365)), 1, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0136 : BasePool := (.node gPool8p70_pool70_part_0134
    gPool8p70_pool70_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0137 : BasePool := (.leaf ⟨((-6157, -4924, -6160),
    (-7876,
    3443, 5120), (-400, 8000, -5995)), 1, 4, 24,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0138 : BasePool := (.leaf ⟨((-9205, -3920, -40), (1136,
    -2765, 9548), (-3752, 8780, 2989)), 3, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0139 : BasePool := (.node gPool8p70_pool70_part_0137
    gPool8p70_pool70_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0140 : BasePool := (.node gPool8p70_pool70_part_0136
    gPool8p70_pool70_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0141 : BasePool := (.node gPool8p70_pool70_part_0133
    gPool8p70_pool70_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0142 : BasePool := (.leaf ⟨((-8075, 1880, 5600), (4376,
    8275, 3532), (-3968, 5300, -7501)),
    4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0143 : BasePool := (.leaf ⟨((3063, -3366, -8910), (-8910,
    2295, -3930), (3366, 9138, -2295)), 0, 1,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0144 : BasePool := (.node gPool8p70_pool70_part_0142
    gPool8p70_pool70_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0145 : BasePool := (.leaf ⟨((-6707, -3476, -6560),
    (-5524,
    8243, 1280), (4960, 4480, -7445)), 1,
    1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0146 : BasePool := (.leaf ⟨((4469, -1408, 8840), (4000,
    -8525, -3380), (8008, 5044, -3245)), 1, 1, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0147 : BasePool := (.node gPool8p70_pool70_part_0145
    gPool8p70_pool70_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0148 : BasePool := (.node gPool8p70_pool70_part_0144
    gPool8p70_pool70_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0149 : BasePool := (.leaf ⟨((-5995, 4480, -6640), (8000,
    3763, -4684), (400, -8116, -5837)),
    3, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0150 : BasePool := (.leaf ⟨((1595, -7540, 6380), (6380,
    -4147, -6496), (7540, 5104, 4147)), 1, 5,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0151 : BasePool := (.node gPool8p70_pool70_part_0149
    gPool8p70_pool70_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0152 : BasePool := (.leaf ⟨((7015, 3818, -6026), (7130,
    -4025, 5750), (-230, -8326, -5543)), 3,
    5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0153 : BasePool := (.leaf ⟨((-5543, -6026, -5750), (230,
    -7015, 7130), (-8326, 3818, 4025)), 1, 4, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0154 : BasePool := (.node gPool8p70_pool70_part_0152
    gPool8p70_pool70_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0155 : BasePool := (.node gPool8p70_pool70_part_0151
    gPool8p70_pool70_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0156 : BasePool := (.node gPool8p70_pool70_part_0148
    gPool8p70_pool70_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0157 : BasePool := (.node gPool8p70_pool70_part_0141
    gPool8p70_pool70_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0158 : BasePool := (.leaf ⟨((-1495, -230, -9890), (-5750,
    -8119, 1058),
    (-8050, 5842, 1081)), 4, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0159 : BasePool := (.leaf ⟨((3289, -3910, 8602), (-3910,
    -8855, -2530),
    (8602, -2530, -4439)), 3, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0160 : BasePool := (.node gPool8p70_pool70_part_0158
    gPool8p70_pool70_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0161 : BasePool := (.leaf ⟨((1575, -5250, 8370), (-450,
    -8505,
    -5250), (9870, 450, -1575)), 0, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0162 : BasePool := (.leaf ⟨((-365, -7580, 6520), (9820,
    955,
    1660),
    (-1880, 6460, 7405)), 1, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0163 : BasePool := (.node gPool8p70_pool70_part_0161
    gPool8p70_pool70_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0164 : BasePool := (.node gPool8p70_pool70_part_0160
    gPool8p70_pool70_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0165 : BasePool := (.leaf ⟨((9485, -1120, -2980), (2320,
    8845, 4060), (2180, -4540, 8645)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0166 : BasePool := (.leaf ⟨((8645, -2980, -4060), (2180,
    9485,
    -2320), (4540, 1120, 8845)), 1, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0167 : BasePool := (.node gPool8p70_pool70_part_0165
    gPool8p70_pool70_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0168 : BasePool := (.leaf ⟨((-5165, 4180, -7480), (4180,
    -6395, -6460), (-7480, -6460, 1555)), 2, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0169 : BasePool := (.leaf ⟨((-8217, -2094, 5310), (150,
    9225, 3870), (-5706, 3258, -7545)), 0, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0170 : BasePool := (.node gPool8p70_pool70_part_0168
    gPool8p70_pool70_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0171 : BasePool := (.node gPool8p70_pool70_part_0167
    gPool8p70_pool70_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0172 : BasePool := (.node gPool8p70_pool70_part_0164
    gPool8p70_pool70_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0173 : BasePool := (.leaf ⟨((1305,
    -6966, 7062), (-2610, -7113, -6534), (9570, -990, -2745)), 0, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0174 : BasePool := (.leaf ⟨((4595,
    -8380, 2960), (-7580, -5435, -3620), (4640, -580, -8845)), 1, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0175 : BasePool := (.node gPool8p70_pool70_part_0173
    gPool8p70_pool70_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0176 : BasePool := (.leaf ⟨((9205, 3880, 560), (-1880,
    3115,
    9320), (3440, -8680, 3595)), 2, 0, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0177 : BasePool := (.leaf ⟨((1805,
    -9440, 2780), (-8240, -2995, -4820), (5380, -1420, -8315)), 3, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0178 : BasePool := (.node gPool8p70_pool70_part_0176
    gPool8p70_pool70_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0179 : BasePool := (.node gPool8p70_pool70_part_0175
    gPool8p70_pool70_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0180 : BasePool := (.leaf ⟨((2631, 1350, 9558), (-2430,
    -9495, 2010), (9342, -2850, -2169)), 0, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0181 : BasePool := (.leaf ⟨((3225, -630, 9450), (7938,
    5625,
    -2334), (-5166, 8250, 2313)), 0, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0182 : BasePool := (.node gPool8p70_pool70_part_0180
    gPool8p70_pool70_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0183 : BasePool := (.leaf ⟨((393, 1926, 9810), (6030,
    7785,
    -1770), (-7974, 5982, -855)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0184 : BasePool := (.leaf ⟨((8505, -5250, -450), (-4470,
    -7641, 4662), (-2790, -3762, -8841)), 0, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0185 : BasePool := (.node gPool8p70_pool70_part_0183
    gPool8p70_pool70_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0186 : BasePool := (.node gPool8p70_pool70_part_0182
    gPool8p70_pool70_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0187 : BasePool := (.node gPool8p70_pool70_part_0179
    gPool8p70_pool70_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0188 : BasePool := (.node gPool8p70_pool70_part_0172
    gPool8p70_pool70_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0189 : BasePool := (.node gPool8p70_pool70_part_0157
    gPool8p70_pool70_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0190 : BasePool := (.leaf ⟨((-5655, 4698, -6786), (-3870,
    -8775, -2850),
    (-7290, 1014, 6777)), 0, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0191 : BasePool := (.leaf ⟨((755, -4220, 9040), (9820,
    -1285, -1420), (1760,
    8980, 4045)), 4, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0192 : BasePool := (.node gPool8p70_pool70_part_0190
    gPool8p70_pool70_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0193 : BasePool := (.leaf ⟨((3303, -6390, 6954), (-5454,
    -7305, -4122),
    (7710, -2430, -5895)), 0, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0194 : BasePool := (.leaf ⟨((3465, -6330, 6930), (6738,
    -3465, -6534),
    (6534, 6930, 3063)), 0, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0195 : BasePool := (.node gPool8p70_pool70_part_0193
    gPool8p70_pool70_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0196 : BasePool := (.node gPool8p70_pool70_part_0192
    gPool8p70_pool70_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0197 : BasePool := (.leaf ⟨((5481, -7830, -2958), (450,
    -3255,
    9450), (-8358, -5310, -1431)), 0, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0198 : BasePool := (.leaf ⟨((-9705, 2430, 90), (-90,
    -729,
    9978),
    (2430, 9678, 729)), 0, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0199 : BasePool := (.node gPool8p70_pool70_part_0197
    gPool8p70_pool70_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0200 : BasePool := (.leaf ⟨((-5481, 8358, 450), (-2958,
    -1431, -9450),
    (-7830, -5310, 3255)), 0, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0201 : BasePool := (.leaf ⟨((-9005, 4360, -20), (-4088,
    -8459, -3440),
    (-1516, -3088, 9395)), 1, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0202 : BasePool := (.node gPool8p70_pool70_part_0200
    gPool8p70_pool70_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0203 : BasePool := (.node gPool8p70_pool70_part_0199
    gPool8p70_pool70_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0204 : BasePool := (.node gPool8p70_pool70_part_0196
    gPool8p70_pool70_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0205 : BasePool := (.leaf ⟨((-5741, 3112, -7580),
    (-6920, 3115, 6520), (4388, 8984, 365)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0206 : BasePool := (.leaf ⟨((8525, 1100, 5120), (3788,
    5459, -7480), (-3616, 8312, 4235)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0207 : BasePool := (.node gPool8p70_pool70_part_0205
    gPool8p70_pool70_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0208 : BasePool := (.leaf ⟨((6139, 52, 7900), (-4420,
    8315, 3380), (-6548, -5564, 5125)), 1, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0209 : BasePool := (.leaf ⟨((629, -7528, 6560), (-5800,
    5075,
    6380), (-8128, -4204, -4045)), 1, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0210 : BasePool := (.node gPool8p70_pool70_part_0208
    gPool8p70_pool70_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0211 : BasePool := (.node gPool8p70_pool70_part_0207
    gPool8p70_pool70_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0212 : BasePool := (.leaf ⟨((-307, -76, -10000),
    (-4276, -9043, 200), (-9040, 4280, 245)), 1, 1, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0213 : BasePool := (.leaf ⟨((9925, -620, -1100), (-164,
    -9275, 3748), (-1252, -3700, -9211)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0214 : BasePool := (.node gPool8p70_pool70_part_0212
    gPool8p70_pool70_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0215 : BasePool := (.leaf ⟨((-7379, 6520, -1772),
    (472, 3115, 9496), (6740, 6920, -2605)), 1, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0216 : BasePool := (.leaf ⟨((-6955, 680, 7160), (-56,
    -9965, 892), (7192, 580, 6931)), 1, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0217 : BasePool := (.node gPool8p70_pool70_part_0215
    gPool8p70_pool70_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0218 : BasePool := (.node gPool8p70_pool70_part_0214
    gPool8p70_pool70_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0219 : BasePool := (.node gPool8p70_pool70_part_0211
    gPool8p70_pool70_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0220 : BasePool := (.node gPool8p70_pool70_part_0204
    gPool8p70_pool70_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0221 : BasePool := (.leaf ⟨((-4805, 5620, -6740), (-6076,
    -7675, -2068), (-6332, 3100, 7099)), 1, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0222 : BasePool := (.leaf ⟨((2803, -80, 9604), (-400,
    9995,
    200), (-9596, -440, 2797)), 1, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0223 : BasePool := (.node gPool8p70_pool70_part_0221
    gPool8p70_pool70_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0224 : BasePool := (.leaf ⟨((-2387, 9460, -2216), (-3700,
    -2995, -8800), (-8984, -1280, 4213)), 1, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0225 : BasePool := (.leaf ⟨((2677, -9320, 2464), (-9640,
    -2605, 620), (64, -2540, -9677)), 1, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0226 : BasePool := (.node gPool8p70_pool70_part_0224
    gPool8p70_pool70_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0227 : BasePool := (.node gPool8p70_pool70_part_0223
    gPool8p70_pool70_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0228 : BasePool := (.leaf ⟨((-5365, 3920, -7480), (5104,
    -5555, -6572), (-6728, -7340, 979)), 1, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0229 : BasePool := (.leaf ⟨((-9083, -2660, 3244), (4180,
    -6395, 6460), (356, 7220, 6917)), 1, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0230 : BasePool := (.node gPool8p70_pool70_part_0228
    gPool8p70_pool70_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0231 : BasePool := (.leaf ⟨((1477, -9860, -836), (6380,
    1595, -7540), (7564, 580, 6523)), 1, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0232 : BasePool := (.leaf ⟨((5555, -7540, -3520), (-7948,
    -6061, 440), (-2464, 2552, -9355)), 1, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0233 : BasePool := (.node gPool8p70_pool70_part_0231
    gPool8p70_pool70_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0234 : BasePool := (.node gPool8p70_pool70_part_0230
    gPool8p70_pool70_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0235 : BasePool := (.node gPool8p70_pool70_part_0227
    gPool8p70_pool70_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0236 : BasePool := (.leaf ⟨((5237, -6016, -6040), (-3616,
    -7987, 4820), (-7720, -340, -6355)), 1,
    4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0237 : BasePool := (.leaf ⟨((-5771, -6272, -5240), (4640,
    -7795, 4220), (-6728, 4, 7405)), 1, 4, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0238 : BasePool := (.node gPool8p70_pool70_part_0236
    gPool8p70_pool70_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0239 : BasePool := (.leaf ⟨((9811, 52, 1960), (-1420,
    7085,
    6920), (-1352, -7064, 6955)), 1, 4, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0240 : BasePool := (.leaf ⟨((-8725, -400, 4880), (-2608,
    8819, -3940), (-4144, -4708, -7795)), 1, 4, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0241 : BasePool := (.node gPool8p70_pool70_part_0239
    gPool8p70_pool70_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0242 : BasePool := (.node gPool8p70_pool70_part_0238
    gPool8p70_pool70_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0243 : BasePool := (.leaf ⟨((-9715, -2080, -1180), (-928,
    7829, -6160), (2204, -5872,
    -7795)), 1, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0244 : BasePool := (.leaf ⟨((-725, 3016, -9512), (1880,
    -9325, -3100), (-9800, -2012,
    109)), 1, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0245 : BasePool := (.node gPool8p70_pool70_part_0243
    gPool8p70_pool70_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0246 : BasePool := (.leaf ⟨((2605, -5048, 8236), (9640,
    811,
    -2552), (620, 8600,
    5075)), 1, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0247 : BasePool := (.leaf ⟨((-8845, 4292, 1856), (-1340,
    -6131, 7792), (4480, 6640, 5995)),
    1, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0248 : BasePool := (.node gPool8p70_pool70_part_0246
    gPool8p70_pool70_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0249 : BasePool := (.node gPool8p70_pool70_part_0245
    gPool8p70_pool70_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0250 : BasePool := (.node gPool8p70_pool70_part_0242
    gPool8p70_pool70_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0251 : BasePool := (.node gPool8p70_pool70_part_0235
    gPool8p70_pool70_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0252 : BasePool := (.node gPool8p70_pool70_part_0220
    gPool8p70_pool70_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0253 : BasePool := (.node gPool8p70_pool70_part_0189
    gPool8p70_pool70_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0254 : BasePool := (.node gPool8p70_pool70_part_0126
    gPool8p70_pool70_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0255 : BasePool := (.leaf ⟨((-205, 8624,
    -5068), (-7280, -3605, -5840), (-6860, 3568, 6349)), 1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0256 : BasePool := (.leaf ⟨((-8845, 4640,
    -580), (-4480, -8053, 3896), (1340, 3704, 9197)), 1, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0257 : BasePool := (.node gPool8p70_pool70_part_0255
    gPool8p70_pool70_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0258 : BasePool := (.leaf ⟨((-2995,
    -3700, -8800), (9460, -2387, -2216), (-1280, -8984, 4213)), 1, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0259 : BasePool := (.leaf ⟨((1915,
    -7844, 5908), (-3380, 5125, 7900), (-9220, -3508, -1669)), 1, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0260 : BasePool := (.node gPool8p70_pool70_part_0258
    gPool8p70_pool70_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0261 : BasePool := (.node gPool8p70_pool70_part_0257
    gPool8p70_pool70_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0262 : BasePool := (.leaf ⟨((5555, -8224, 1268), (8320,
    5515, -680), (-140, 1432, 9901)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0263 : BasePool := (.leaf ⟨((-3835, 7004, -6028), (8980,
    1285, -4220), (-2180, -7028, -6779)), 1, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0264 : BasePool := (.node gPool8p70_pool70_part_0262
    gPool8p70_pool70_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0265 : BasePool := (.leaf ⟨((-3955, 9152, 836), (-1760,
    139,
    -9848), (-9020, -4040, 1555)), 1, 5, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0266 : BasePool := (.leaf ⟨((-2797, 6404, -7160), (9404,
    3347, -680), (1960, -6920, -6955)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0267 : BasePool := (.node gPool8p70_pool70_part_0265
    gPool8p70_pool70_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0268 : BasePool := (.node gPool8p70_pool70_part_0264
    gPool8p70_pool70_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0269 : BasePool := (.node gPool8p70_pool70_part_0261
    gPool8p70_pool70_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0270 : BasePool := (.leaf ⟨((2285, -4420, 8680), (3268,
    -8051, -4960), (9176, 3968, -395)), 2, 1,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0271 : BasePool := (.leaf ⟨((6157, 2176, 7580), (7424,
    -4843, -4640), (2660, 8480, -4595)), 2, 1, 22,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0272 : BasePool := (.node gPool8p70_pool70_part_0270
    gPool8p70_pool70_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0273 : BasePool := (.leaf ⟨((5459, -7480, -3788), (8312,
    4235, 3616), (-1100, -5120, 8525)), 2, 2,
    1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0274 : BasePool := (.leaf ⟨((8813, -1060, -4616), (4700,
    755, 8800), (-584, -9920, 1163)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0275 : BasePool := (.node gPool8p70_pool70_part_0273
    gPool8p70_pool70_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0276 : BasePool := (.node gPool8p70_pool70_part_0272
    gPool8p70_pool70_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0277 : BasePool := (.leaf ⟨((8555, 4880, -1760), (-5104,
    8525, -1172), (928, 1900, 9779)), 2, 2,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0278 : BasePool := (.leaf ⟨((-7501, 5600, 3532), (-3968,
    -8075, 4376), (5300, 1880, 8275)), 2, 2, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0279 : BasePool := (.node gPool8p70_pool70_part_0277
    gPool8p70_pool70_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0280 : BasePool := (.leaf ⟨((-9349, -1420, 3268), (668,
    8315, 5524), (-3500, 5380, -7675)), 2, 2,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0281 : BasePool := (.leaf ⟨((7795, -4880, -3940), (-4144,
    -8725, 2608), (-4708, -400, -8819)), 2, 2, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0282 : BasePool := (.node gPool8p70_pool70_part_0280
    gPool8p70_pool70_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0283 : BasePool := (.node gPool8p70_pool70_part_0279
    gPool8p70_pool70_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0284 : BasePool := (.node gPool8p70_pool70_part_0276
    gPool8p70_pool70_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0285 : BasePool := (.node gPool8p70_pool70_part_0269
    gPool8p70_pool70_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0286 : BasePool := (.leaf ⟨((-6349, 6860, 3568), (5068,
    205,
    8624), (5840,
    7280, -3605)), 2, 2, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0287 : BasePool := (.leaf ⟨((-9365, 3280, 1280), (944,
    -1165, 9892), (3392, 9380,
    781)), 2, 2, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0288 : BasePool := (.node gPool8p70_pool70_part_0286
    gPool8p70_pool70_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0289 : BasePool := (.leaf ⟨((7693, 6160, 1724), (2000,
    245,
    -9800), (-6076, 7880,
    -1043)), 2, 2, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0290 : BasePool := (.leaf ⟨((-2885, 9580, 20), (1828,
    571,
    -9820), (-9404, -2828,
    -1915)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0291 : BasePool := (.node gPool8p70_pool70_part_0289
    gPool8p70_pool70_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0292 : BasePool := (.node gPool8p70_pool70_part_0288
    gPool8p70_pool70_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0293 : BasePool := (.leaf ⟨((-4843, -2176, -8480),
    (-7424,
    6157, 2660),
    (4640, 7580, -4595)), 2, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0294 : BasePool := (.leaf ⟨((-5611, -3952, -7280),
    (-5200,
    8525, -620),
    (6448, 3436, -6835)), 2, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0295 : BasePool := (.node gPool8p70_pool70_part_0293
    gPool8p70_pool70_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0296 : BasePool := (.leaf ⟨((4997, -6796, 5380), (7204,
    -197,
    -6940), (4820, 7340, 4795)), 2, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0297 : BasePool := (.leaf ⟨((3277, -5036, 8000), (8236,
    5677, 200),
    (-4640, 6520, 6005)), 2, 4, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0298 : BasePool := (.node gPool8p70_pool70_part_0296
    gPool8p70_pool70_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0299 : BasePool := (.node gPool8p70_pool70_part_0295
    gPool8p70_pool70_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0300 : BasePool := (.node gPool8p70_pool70_part_0292
    gPool8p70_pool70_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0301 : BasePool := (.leaf ⟨((-5075, 4756, -7192),
    (-620, -8525, -5200), (-8600, -2192, 4619)), 2, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0302 : BasePool := (.leaf ⟨((-1595, 8236, -5452),
    (9820, 1915, 20), (1060, -5348, -8389)), 2, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0303 : BasePool := (.node gPool8p70_pool70_part_0301
    gPool8p70_pool70_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0304 : BasePool := (.leaf ⟨((-3445, 6080, -7160),
    (-8480, 1267, 5156), (4040, 7844, 4717)), 2, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0305 : BasePool := (.leaf ⟨((7795, -6080, -1540), (-1280,
    -3947, 9104), (-6140, -6896, -3853)), 2, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0306 : BasePool := (.node gPool8p70_pool70_part_0304
    gPool8p70_pool70_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0307 : BasePool := (.node gPool8p70_pool70_part_0303
    gPool8p70_pool70_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0308 : BasePool := (.leaf ⟨((-9275, 3748,
    164), (-3700, -9211, 1252), (620, 1100, 9925)), 2, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0309 : BasePool := (.leaf ⟨((-7315, -3868, -5624),
    (2020, -9101, 3632), (-6520, 1520, 7435)), 2, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0310 : BasePool := (.node gPool8p70_pool70_part_0308
    gPool8p70_pool70_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0311 : BasePool := (.leaf ⟨((8845, -3248,
    -3364), (-3760, -661, -9248), (2780, 9440, -1805)), 2, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0312 : BasePool := (.leaf ⟨((595, -8780,
    4760), (-4940, -4403, -7504), (8680, -1904, -4597)), 2, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0313 : BasePool := (.node gPool8p70_pool70_part_0311
    gPool8p70_pool70_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0314 : BasePool := (.node gPool8p70_pool70_part_0310
    gPool8p70_pool70_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0315 : BasePool := (.node gPool8p70_pool70_part_0307
    gPool8p70_pool70_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0316 : BasePool := (.node gPool8p70_pool70_part_0300
    gPool8p70_pool70_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0317 : BasePool := (.node gPool8p70_pool70_part_0285
    gPool8p70_pool70_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0318 : BasePool := (.leaf ⟨((1301, -4640, 8768), (32,
    8845,
    4676), (-9920, -580, 1165)), 3, 2, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0319 : BasePool := (.leaf ⟨((-8627, -1420, 4864), (-3980,
    -4045, -8240), (3136, -9040, 2923)), 3, 2, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0320 : BasePool := (.node gPool8p70_pool70_part_0318
    gPool8p70_pool70_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0321 : BasePool := (.leaf ⟨((8837, -260, -4684), (3700,
    -5755, 7300), (-2884, -8180, -4987)), 3, 2,
    21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0322 : BasePool := (.leaf ⟨((4997, -7580, -4204), (-7220,
    -955, -6860), (4796, 6460, -5947)), 3, 2, 21,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0323 : BasePool := (.node gPool8p70_pool70_part_0321
    gPool8p70_pool70_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0324 : BasePool := (.node gPool8p70_pool70_part_0320
    gPool8p70_pool70_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0325 : BasePool := (.leaf ⟨((-6637, 6460, -3784), (4220,
    7405, 5240), (6184, 1880, -7637)),
    3, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0326 : BasePool := (.leaf ⟨((3443, -8000, -4924), (5120,
    5995, -6160), (7876, -400, 6157)), 3, 3,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0327 : BasePool := (.node gPool8p70_pool70_part_0325
    gPool8p70_pool70_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0328 : BasePool := (.leaf ⟨((-3541, 9160, -1912), (3688,
    3245, 8716), (8600, 2380, -4525)), 3, 3,
    6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0329 : BasePool := (.leaf ⟨((-8819, 2180, 4192), (-892,
    -9485, 3056), (4640, 2320, 8555)), 3, 3, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0330 : BasePool := (.node gPool8p70_pool70_part_0328
    gPool8p70_pool70_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0331 : BasePool := (.node gPool8p70_pool70_part_0327
    gPool8p70_pool70_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0332 : BasePool := (.node gPool8p70_pool70_part_0324
    gPool8p70_pool70_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0333 : BasePool := (.leaf ⟨((8813, 1060, 4616), (-4700,
    755,
    8800), (584, -9920,
    1163)), 3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0334 : BasePool := (.leaf ⟨((5075, -6380, -5800), (-7724,
    -6355, 232), (-3832, 4360,
    -8149)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0335 : BasePool := (.node gPool8p70_pool70_part_0333
    gPool8p70_pool70_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0336 : BasePool := (.leaf ⟨((7445, 4480, -4960), (6656,
    -5645, 4892), (-608,
    -6940, -7181)), 3, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0337 : BasePool := (.leaf ⟨((3307, -8800, 3424), (-9440,
    -2995, 1420), (-224,
    -3700, -9293)), 3, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0338 : BasePool := (.node gPool8p70_pool70_part_0336
    gPool8p70_pool70_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0339 : BasePool := (.node gPool8p70_pool70_part_0335
    gPool8p70_pool70_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0340 : BasePool := (.leaf ⟨((2059, -5800, 7888), (8488,
    5075,
    1516), (-4880, 6380, 5965)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0341 : BasePool := (.leaf ⟨((1925, -9380, 2900), (-9716,
    -2245, -812),
    (1412, -2660, -9541)), 3, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0342 : BasePool := (.node gPool8p70_pool70_part_0340
    gPool8p70_pool70_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0343 : BasePool := (.leaf ⟨((-7379, 6740, 472), (1772,
    2605,
    -9496),
    (-6520, -6920, -3115)), 3, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0344 : BasePool := (.leaf ⟨((1477, -9436, 2980), (-4564,
    -3323, -8260),
    (8780, -140, -4795)), 3, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0345 : BasePool := (.node gPool8p70_pool70_part_0343
    gPool8p70_pool70_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0346 : BasePool := (.node gPool8p70_pool70_part_0342
    gPool8p70_pool70_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0347 : BasePool := (.node gPool8p70_pool70_part_0339
    gPool8p70_pool70_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0348 : BasePool := (.node gPool8p70_pool70_part_0332
    gPool8p70_pool70_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0349 : BasePool := (.leaf ⟨((-8261, -5452,
    -1460), (4220, -7685, 4820), (-3748, 3364, 8645)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0350 : BasePool := (.leaf ⟨((-6523, 7564, -580),
    (-836, -1477, -9860), (-7540, -6380, 1595)), 3, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0351 : BasePool := (.node gPool8p70_pool70_part_0349
    gPool8p70_pool70_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0352 : BasePool := (.leaf ⟨((-5995, 6160,
    5120), (-7568, -6451, -1100), (2624, -4532, 8525)), 3, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0353 : BasePool := (.leaf ⟨((3923, 6136, 6860),
    (-7064, -2773, 6520), (5900, -7400, 3245)), 3, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0354 : BasePool := (.node gPool8p70_pool70_part_0352
    gPool8p70_pool70_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0355 : BasePool := (.node gPool8p70_pool70_part_0351
    gPool8p70_pool70_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0356 : BasePool := (.leaf ⟨((5755,
    -7780, -2540), (3700, 5243, -7676), (7300, 3476, 5893)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0357 : BasePool := (.leaf ⟨((9925, 164,
    1252), (620, -9275, -3700), (1100, 3748, -9211)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0358 : BasePool := (.node gPool8p70_pool70_part_0356
    gPool8p70_pool70_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0359 : BasePool := (.leaf ⟨((7405, -1660,
    6520), (5380, 7283, -4256), (-4040, 6656, 6283)), 3, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0360 : BasePool := (.leaf ⟨((8315, 2092, 5156),
    (2780, 6469, -7108), (-4820, 7340, 4795)), 3, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0361 : BasePool := (.node gPool8p70_pool70_part_0359
    gPool8p70_pool70_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0362 : BasePool := (.node gPool8p70_pool70_part_0358
    gPool8p70_pool70_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0363 : BasePool := (.node gPool8p70_pool70_part_0355
    gPool8p70_pool70_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0364 : BasePool := (.leaf ⟨((-5645, 2864, -7748), (80,
    -9365, -3520), (-8260, -2048, 5261)), 3, 5, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0365 : BasePool := (.leaf ⟨((2605, 3560, 8980), (6280,
    6443,
    -4376), (-7340, 6776, -557)), 3, 5, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0366 : BasePool := (.node gPool8p70_pool70_part_0364
    gPool8p70_pool70_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0367 : BasePool := (.leaf ⟨((-3731, 8792, -2980), (-8680,
    -2165, 4480), (3292, 4256, 8435)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0368 : BasePool := (.leaf ⟨((2171, 2428, 9460), (1940,
    -9605, 2020), (9572, 1396, -2555)), 4, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0369 : BasePool := (.node gPool8p70_pool70_part_0367
    gPool8p70_pool70_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0370 : BasePool := (.node gPool8p70_pool70_part_0366
    gPool8p70_pool70_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0371 : BasePool := (.leaf ⟨((-7381, 4792, -4760), (5720,
    685, -8180), (-3592, -8756, -3245)), 4, 1, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0372 : BasePool := (.leaf ⟨((-3443, 6560, -6724), (-6560,
    -6805, -3280), (-6724, 3280, 6643)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0373 : BasePool := (.node gPool8p70_pool70_part_0371
    gPool8p70_pool70_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0374 : BasePool := (.leaf ⟨((-1211, -1900, -9748),
    (-8348,
    -5125, 2036), (-5380, 8380, -965)), 4, 2, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0375 : BasePool := (.leaf ⟨((-3973, 8620, -3164), (-580,
    3205, 9460), (9164, 3940, -773)), 4, 2, 24,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0376 : BasePool := (.node gPool8p70_pool70_part_0374
    gPool8p70_pool70_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0377 : BasePool := (.node gPool8p70_pool70_part_0373
    gPool8p70_pool70_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0378 : BasePool := (.node gPool8p70_pool70_part_0370
    gPool8p70_pool70_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0379 : BasePool := (.node gPool8p70_pool70_part_0363
    gPool8p70_pool70_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0380 : BasePool := (.node gPool8p70_pool70_part_0348
    gPool8p70_pool70_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0381 : BasePool := (.node gPool8p70_pool70_part_0317
    gPool8p70_pool70_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0382 : BasePool := (.leaf ⟨((1861, -9820, 452), (-4652,
    -1285, -8764), (8660, 1420, -4805)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0383 : BasePool := (.leaf ⟨((-7685, 6380, -580), (6268,
    7301,
    -2740), (-1324, -2468, -9605)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0384 : BasePool := (.node gPool8p70_pool70_part_0382
    gPool8p70_pool70_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0385 : BasePool := (.leaf ⟨((83, -6644, 7480), (-8756,
    -3667, -3160), (4840, -6520, -5845)), 4, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0386 : BasePool := (.leaf ⟨((-3115, 6520, -6920), (-472,
    -7379, -6740), (-9496, -1772, 2605)), 4, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0387 : BasePool := (.node gPool8p70_pool70_part_0385
    gPool8p70_pool70_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0388 : BasePool := (.node gPool8p70_pool70_part_0384
    gPool8p70_pool70_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0389 : BasePool := (.leaf ⟨((9925, 1100,
    620), (-1252, 9211, 3700), (-164, -3748, 9275)), 4, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0390 : BasePool := (.leaf ⟨((5051, 532, 8620),
    (-6460, -6395, 4180), (5732, -7676, -2885)), 4, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0391 : BasePool := (.node gPool8p70_pool70_part_0389
    gPool8p70_pool70_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0392 : BasePool := (.leaf ⟨((-1165, 7588,
    -6416), (-9820, 109, 1912), (1520, 6520, 7435)), 4, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0393 : BasePool := (.leaf ⟨((-7675, 6076, 2068),
    (-5620, -4805, -6740), (-3100, -6332, 7099)), 4, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0394 : BasePool := (.node gPool8p70_pool70_part_0392
    gPool8p70_pool70_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0395 : BasePool := (.node gPool8p70_pool70_part_0391
    gPool8p70_pool70_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0396 : BasePool := (.node gPool8p70_pool70_part_0388
    gPool8p70_pool70_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0397 : BasePool := (.leaf ⟨((7795, -5680, 2660), (4880,
    2827, -8264), (3940, 7736, 4973)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0398 : BasePool := (.leaf ⟨((1081, 1058, 9890), (5842,
    -8119, 230), (8050, 5750, -1495)), 4, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0399 : BasePool := (.node gPool8p70_pool70_part_0397
    gPool8p70_pool70_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0400 : BasePool := (.leaf ⟨((4025, 7130, -5750), (3818,
    -7015, -6026), (-8326, 230, -5543)), 2, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0401 : BasePool := (.leaf ⟨((-8441, 4462, -2990), (4738,
    8809, -230), (2530, -1610, -9545)), 1, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0402 : BasePool := (.node gPool8p70_pool70_part_0400
    gPool8p70_pool70_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0403 : BasePool := (.node gPool8p70_pool70_part_0399
    gPool8p70_pool70_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0404 : BasePool := (.leaf ⟨((-1081, -8050, 5842), (-9890,
    1495, 230), (-1058, -5750, -8119)), 2, 2, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0405 : BasePool := (.leaf ⟨((3703, -9154, -1610), (8050,
    4025, -4370), (4646, 322, 8855)), 3, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0406 : BasePool := (.node gPool8p70_pool70_part_0404
    gPool8p70_pool70_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0407 : BasePool := (.leaf ⟨((-585, 6630, -7470), (-1530,
    7335, 6630), (9870, 1530, 585)), 0, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0408 : BasePool := (.leaf ⟨((-2985, -1098, 9486), (3870,
    -9225, 150), (8730, 3714, 3177)), 0, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0409 : BasePool := (.node gPool8p70_pool70_part_0407
    gPool8p70_pool70_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0410 : BasePool := (.node gPool8p70_pool70_part_0406
    gPool8p70_pool70_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0411 : BasePool := (.node gPool8p70_pool70_part_0403
    gPool8p70_pool70_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0412 : BasePool := (.node gPool8p70_pool70_part_0396
    gPool8p70_pool70_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0413 : BasePool := (.leaf ⟨((-7335, 6222, -2754), (6630,
    5625, -4950), (-1530, -5454,
    -8247)), 0, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0414 : BasePool := (.leaf ⟨((-7575, -4050, -5130),
    (-1674,
    8793, -4470), (6318, -2526,
    -7335)), 0, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0415 : BasePool := (.node gPool8p70_pool70_part_0413
    gPool8p70_pool70_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0416 : BasePool := (.leaf ⟨((-9, -9870, -1638), (6090,
    -1305, 7830), (-7938, -990,
    6009)), 0, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0417 : BasePool := (.leaf ⟨((-6345, -5130, -5790),
    (-7470,
    6009, 2862), (2010, 6138,
    -7641)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0418 : BasePool := (.node gPool8p70_pool70_part_0416
    gPool8p70_pool70_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0419 : BasePool := (.node gPool8p70_pool70_part_0415
    gPool8p70_pool70_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0420 : BasePool := (.leaf ⟨((4595, 4640, -7580), (2960,
    -8845, -3620),
    (-8380, -580, -5435)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0421 : BasePool := (.leaf ⟨((3955, 1760, -9020), (-6160,
    7795, -1180),
    (6820, 6020, 4165)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0422 : BasePool := (.node gPool8p70_pool70_part_0420
    gPool8p70_pool70_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0423 : BasePool := (.leaf ⟨((-1235, 4820, 8680), (-980,
    8645, -4940),
    (-9880, -1460, -595)), 3, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0424 : BasePool := (.leaf ⟨((7405, -6520, -1660), (-1880,
    365, -9820),
    (6460, 7580, -955)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0425 : BasePool := (.node gPool8p70_pool70_part_0423
    gPool8p70_pool70_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0426 : BasePool := (.node gPool8p70_pool70_part_0422
    gPool8p70_pool70_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0427 : BasePool := (.node gPool8p70_pool70_part_0419
    gPool8p70_pool70_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0428 : BasePool := (.leaf ⟨((3303, 6954, 6390), (7710,
    -5895, 2430), (5454, 4122, -7305)), 0, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0429 : BasePool := (.leaf ⟨((-7545, 6030, 2610), (6282,
    7785,
    174), (-1926, 1770, -9657)), 0, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0430 : BasePool := (.node gPool8p70_pool70_part_0428
    gPool8p70_pool70_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0431 : BasePool := (.leaf ⟨((6201, 6282, 4710), (-7218,
    2199,
    6570), (3090, -7470, 5895)), 0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0432 : BasePool := (.leaf ⟨((4455, -8730, 2010), (-8910,
    -4551, -18),
    (930, -1782, -9801)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0433 : BasePool := (.node gPool8p70_pool70_part_0431
    gPool8p70_pool70_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0434 : BasePool := (.node gPool8p70_pool70_part_0430
    gPool8p70_pool70_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0435 : BasePool := (.leaf ⟨((-7305, -5454, -4122),
    (-6390,
    3303, 6954), (-2430, 7710, -5895)), 0, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0436 : BasePool := (.leaf ⟨((-8005, 2660, -5380), (5972,
    4421,
    -6700), (596, -8572, -5125)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0437 : BasePool := (.node gPool8p70_pool70_part_0435
    gPool8p70_pool70_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0438 : BasePool := (.leaf ⟨((9365, -3280, 1280), (-2992,
    -9331, -2020), (1856, 1508, -9715)), 1, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0439 : BasePool := (.leaf ⟨((-3605, -5840, -7280),
    (-3568,
    -6349, 6860), (-8624, 5068, 205)), 1, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0440 : BasePool := (.node gPool8p70_pool70_part_0438
    gPool8p70_pool70_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0441 : BasePool := (.node gPool8p70_pool70_part_0437
    gPool8p70_pool70_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0442 : BasePool := (.node gPool8p70_pool70_part_0434
    gPool8p70_pool70_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0443 : BasePool := (.node gPool8p70_pool70_part_0427
    gPool8p70_pool70_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0444 : BasePool := (.node gPool8p70_pool70_part_0412
    gPool8p70_pool70_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0445 : BasePool := (.leaf ⟨((-757, 5624, 8240), (-9976,
    -493, -580), (80, -8260, 5645)), 1, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0446 : BasePool := (.leaf ⟨((-557, -7340, -6776), (8980,
    2605, -3560), (4376, -6280, 6443)), 1, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0447 : BasePool := (.node gPool8p70_pool70_part_0445
    gPool8p70_pool70_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0448 : BasePool := (.leaf ⟨((6157, -7580, 2176), (2660,
    4595, 8480), (-7424, -4640, 4843)), 1, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0449 : BasePool := (.leaf ⟨((-499, -6160, 7868), (-9968,
    -245, -824), (700, -7880, -6125)), 1, 2, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0450 : BasePool := (.node gPool8p70_pool70_part_0448
    gPool8p70_pool70_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0451 : BasePool := (.node gPool8p70_pool70_part_0447
    gPool8p70_pool70_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0452 : BasePool := (.leaf ⟨((4883, -1240, -8644), (8680,
    -395, 4960), (-956, -9920, 883)), 1, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0453 : BasePool := (.leaf ⟨((-1669, -7900, -5908), (3508,
    5125, -7844), (9220, -3380, 1915)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0454 : BasePool := (.node gPool8p70_pool70_part_0452
    gPool8p70_pool70_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0455 : BasePool := (.leaf ⟨((1555, 8380, -5240), (-8644,
    3725, 3392), (4792, 4000, 7819)), 1, 3, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0456 : BasePool := (.leaf ⟨((-6637, -6460, -3784),
    (-4220,
    7405, -5240), (6184, -1880, -7637)), 1, 3, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0457 : BasePool := (.node gPool8p70_pool70_part_0455
    gPool8p70_pool70_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0458 : BasePool := (.node gPool8p70_pool70_part_0454
    gPool8p70_pool70_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0459 : BasePool := (.node gPool8p70_pool70_part_0451
    gPool8p70_pool70_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0460 : BasePool := (.leaf ⟨((-3541, 5288, -7720), (6520,
    7315, 2020), (6712, -4316, -6035)),
    1, 4, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0461 : BasePool := (.leaf ⟨((3475, -4700, 8120), (5788,
    -5741, -5800), (7384, 6712, 725)), 2, 1,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0462 : BasePool := (.node gPool8p70_pool70_part_0460
    gPool8p70_pool70_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0463 : BasePool := (.leaf ⟨((-7405, 4040, 5380), (-232,
    -8149, 5800), (6724, 4168, 6125)), 2, 4,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0464 : BasePool := (.leaf ⟨((1709, 8588, 4840), (-7220,
    4435, -5320), (-6712, -2584, 6955)), 2, 4, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0465 : BasePool := (.node gPool8p70_pool70_part_0463
    gPool8p70_pool70_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0466 : BasePool := (.node gPool8p70_pool70_part_0462
    gPool8p70_pool70_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0467 : BasePool := (.leaf ⟨((2005, 7720, -6040), (-9800,
    1453, -1396), (-200, 6196, 7853)),
    2, 5, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0468 : BasePool := (.leaf ⟨((4805, 8540, 2020), (8660,
    -4987, 484), (1420, 1516, -9787)), 2, 5,
    23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0469 : BasePool := (.node gPool8p70_pool70_part_0467
    gPool8p70_pool70_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0470 : BasePool := (.leaf ⟨((1165, 8768, -4676), (-9920,
    1301, -32), (580, 4640, 8845)), 3, 5,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0471 : BasePool := (.leaf ⟨((-9595, 1540, -2380), (2380,
    -187, -9716), (-1540, -9884, -187)), 3, 5, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0472 : BasePool := (.node gPool8p70_pool70_part_0470
    gPool8p70_pool70_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0473 : BasePool := (.node gPool8p70_pool70_part_0469
    gPool8p70_pool70_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0474 : BasePool := (.node gPool8p70_pool70_part_0466
    gPool8p70_pool70_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0475 : BasePool := (.node gPool8p70_pool70_part_0459
    gPool8p70_pool70_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0476 : BasePool := (.leaf ⟨((1555, 260, 9880), (260,
    9997,
    -304), (-9880,
    304, 1547)), 3, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0477 : BasePool := (.leaf ⟨((7237, -5884, 3620), (-1684,
    -6587, -7340), (6700, 4700,
    -5755)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0478 : BasePool := (.node gPool8p70_pool70_part_0476
    gPool8p70_pool70_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0479 : BasePool := (.leaf ⟨((-5299, -332, -8480), (2740,
    9395, -2080), (8032,
    -3424, -4885)), 4, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0480 : BasePool := (.leaf ⟨((-2923, 3136, 9040), (-4864,
    -8627, 1420), (8240,
    -3980, 4045)), 4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0481 : BasePool := (.node gPool8p70_pool70_part_0479
    gPool8p70_pool70_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0482 : BasePool := (.node gPool8p70_pool70_part_0478
    gPool8p70_pool70_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0483 : BasePool := (.leaf ⟨((-955, 6460, -7580), (8852,
    -2939,
    -3620), (-4564, -7052, -5435)), 4, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0484 : BasePool := (.leaf ⟨((-8147, 5720, 1004), (-200,
    -2005,
    9800), (5804, 7960, 1747)), 4, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0485 : BasePool := (.node gPool8p70_pool70_part_0483
    gPool8p70_pool70_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0486 : BasePool := (.leaf ⟨((2005, 5720, -7960), (9464,
    -3245,
    52), (-2552, -7540, -6061)), 4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0487 : BasePool := (.leaf ⟨((-1915, -20, 9820), (-9404,
    2885, -1828),
    (-2828, -9580, -571)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0488 : BasePool := (.node gPool8p70_pool70_part_0486
    gPool8p70_pool70_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0489 : BasePool := (.node gPool8p70_pool70_part_0485
    gPool8p70_pool70_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0490 : BasePool := (.node gPool8p70_pool70_part_0482
    gPool8p70_pool70_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0491 : BasePool := (.leaf ⟨((-307, 4276, 9040),
    (76, -9043, 4280), (10000, 200, 245)), 4, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0492 : BasePool := (.leaf ⟨((685, 5720, 8180), (4792,
    -7381,
    4760), (8756, 3592, -3245)), 4, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0493 : BasePool := (.node gPool8p70_pool70_part_0491
    gPool8p70_pool70_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0494 : BasePool := (.leaf ⟨((1595, 7540, -6380), (1732,
    6149,
    7700), (9724, -2332, -325)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0495 : BasePool := (.leaf ⟨((-3259, -4388, 8380), (3500,
    7675, 5380),
    (-8788, 4684, -965)), 4, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0496 : BasePool := (.node gPool8p70_pool70_part_0494
    gPool8p70_pool70_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0497 : BasePool := (.node gPool8p70_pool70_part_0493
    gPool8p70_pool70_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0498 : BasePool := (.leaf ⟨((4147, -6496, 6380), (-1504,
    -7403, -6560), (8980, 1760, -4045)), 4, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0499 : BasePool := (.leaf ⟨((-245, 9968, 824), (6160,
    -499,
    7868), (7880, 700, -6125)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0500 : BasePool := (.node gPool8p70_pool70_part_0498
    gPool8p70_pool70_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0501 : BasePool := (.leaf ⟨((5645, -80, 8260), (8240,
    757,
    -5624), (-580, 9976, 493)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0502 : BasePool := (.leaf ⟨((-595, -9880, 1460), (8680,
    -1235, -4820),
    (4940, 980, 8645)), 1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0503 : BasePool := (.node gPool8p70_pool70_part_0501
    gPool8p70_pool70_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0504 : BasePool := (.node gPool8p70_pool70_part_0500
    gPool8p70_pool70_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0505 : BasePool := (.node gPool8p70_pool70_part_0497
    gPool8p70_pool70_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0506 : BasePool := (.node gPool8p70_pool70_part_0490
    gPool8p70_pool70_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0507 : BasePool := (.node gPool8p70_pool70_part_0475
    gPool8p70_pool70_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0508 : BasePool := (.node gPool8p70_pool70_part_0444
    gPool8p70_pool70_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0509 : BasePool := (.node gPool8p70_pool70_part_0381
    gPool8p70_pool70_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p70_pool70_part_0510 : BasePool := (.node gPool8p70_pool70_part_0254
    gPool8p70_pool70_part_0509)

/-- Generated certificate root. -/
noncomputable def pool70 : BasePool := gPool8p70_pool70_part_0510

theorem pool70_ok : poolValid 23 29 dirs23 dirs29 pool70 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
