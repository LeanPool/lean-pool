/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p3 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool3` for the quad geo pool1p3 case. -/
noncomputable abbrev gPool1p3_pool3_part_0000 : BasePool := (.leaf ⟨((595, 1400, 4600), (680, -4613,
    1316), (4760, 484, -763)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0001 : BasePool := (.leaf ⟨((3995, 1708, 2144), (-340,
    4069,
    -2608),
    (-2720, 2000, 3475)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0002 : BasePool := (.node gPool1p3_pool3_part_0000
    gPool1p3_pool3_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0003 : BasePool := (.leaf ⟨((2275, -4012, -1484), (-700,
    1309,
    -4612), (4220, 2380, 35)), 3, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0004 : BasePool := (.leaf ⟨((-2725, -2576, 3068), (-3280,
    3565, 80),
    (-2300, -2032, -3749)), 3, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0005 : BasePool := (.node gPool1p3_pool3_part_0003
    gPool1p3_pool3_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0006 : BasePool := (.node gPool1p3_pool3_part_0002
    gPool1p3_pool3_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0007 : BasePool := (.leaf ⟨((-3995, 2720, 340), (-2560,
    -3917, 1256), (980, 856, 4667)), 3, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0008 : BasePool := (.leaf ⟨((1915, -4156, -1592), (2180,
    -635,
    4280), (-3880, -2408, 1619)), 3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0009 : BasePool := (.node gPool1p3_pool3_part_0007
    gPool1p3_pool3_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0010 : BasePool := (.leaf ⟨((1075, -2488, -4016), (200,
    -4091, 2588), (-4720, -740, -805)), 3, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0011 : BasePool := (.leaf ⟨((-3995, 752, -2636), (1360,
    4589,
    -752), (2380, -1360, -3995)), 3, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0012 : BasePool := (.node gPool1p3_pool3_part_0010
    gPool1p3_pool3_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0013 : BasePool := (.node gPool1p3_pool3_part_0009
    gPool1p3_pool3_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0014 : BasePool := (.node gPool1p3_pool3_part_0006
    gPool1p3_pool3_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0015 : BasePool := (.leaf ⟨((3299, 3532,
    340), (-1220, 1565, -4420), (-3332, 2924, 1955)), 4, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0016 : BasePool := (.leaf ⟨((-4069, 2608, 340),
    (2000, 3475, -2720), (-1708, -2144, -3995)), 4, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0017 : BasePool := (.node gPool1p3_pool3_part_0015
    gPool1p3_pool3_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0018 : BasePool := (.leaf ⟨((2909, 1012,
    -3740), (3740, -1955, 2380), (-1012, -4316, -1955)), 4, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0019 : BasePool := (.leaf ⟨((3451, 68, -3400),
    (-2620, -3035, -2720), (-2168, 3776, -2125)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0020 : BasePool := (.node gPool1p3_pool3_part_0018
    gPool1p3_pool3_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0021 : BasePool := (.node gPool1p3_pool3_part_0017
    gPool1p3_pool3_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0022 : BasePool := (.leaf ⟨((1075,
    -3400, -3280), (4168, -901, 2300), (-2224, -3332, 2725)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0023 : BasePool := (.leaf ⟨((-91, -4688,
    -1220), (-2000, -1075, 4280), (-4412, 584, -1915)), 4, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0024 : BasePool := (.node gPool1p3_pool3_part_0022
    gPool1p3_pool3_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0025 : BasePool := (.leaf ⟨((-3475,
    -800, 3280), (-3232, 2149, -2900), (-976, -4268, -2075)), 4, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0026 : BasePool := (.leaf ⟨((-4435, 1720,
    -920), (1192, 581, -4660), (-1544, -4492, -955)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0027 : BasePool := (.node gPool1p3_pool3_part_0025
    gPool1p3_pool3_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0028 : BasePool := (.node gPool1p3_pool3_part_0024
    gPool1p3_pool3_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0029 : BasePool := (.node gPool1p3_pool3_part_0021
    gPool1p3_pool3_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0030 : BasePool := (.node gPool1p3_pool3_part_0014
    gPool1p3_pool3_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0031 : BasePool := (.leaf ⟨((3869, -308, -2900), (220,
    4835,
    -220), (2908, 44, 3875)), 4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0032 : BasePool := (.leaf ⟨((-2467, 3244, 2620), (-1244,
    2333,
    -4060), (-3980, -2740, -355)), 4, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0033 : BasePool := (.node gPool1p3_pool3_part_0031
    gPool1p3_pool3_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0034 : BasePool := (.leaf ⟨((2725, -4000, -220), (-3808,
    -2669, 1360), (-1244, -592, -4645)), 4, 1, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0035 : BasePool := (.leaf ⟨((-1979, 1928, 3980), (3400,
    -2125,
    2720), (2828, 3904, -485)), 4, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0036 : BasePool := (.node gPool1p3_pool3_part_0034
    gPool1p3_pool3_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0037 : BasePool := (.node gPool1p3_pool3_part_0033
    gPool1p3_pool3_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0038 : BasePool := (.leaf ⟨((-1445, 3740, 2720), (668,
    -2651,
    4000), (4576, 1568, 275)), 4, 1, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0039 : BasePool := (.leaf ⟨((-4379, -640, -1972), (1472,
    -4205, -1904), (-1460, -2320, 3995)), 4, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0040 : BasePool := (.node gPool1p3_pool3_part_0038
    gPool1p3_pool3_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0041 : BasePool := (.leaf ⟨((-3491, 3260, 812), (-3188,
    -2845,
    -2284), (-1060, -2180, 4195)), 4, 2,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0042 : BasePool := (.leaf ⟨((-4435, -1880, 520), (-824,
    635,
    -4732), (1768, -4420, -901)), 4, 2, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0043 : BasePool := (.node gPool1p3_pool3_part_0041
    gPool1p3_pool3_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0044 : BasePool := (.node gPool1p3_pool3_part_0040
    gPool1p3_pool3_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0045 : BasePool := (.node gPool1p3_pool3_part_0037
    gPool1p3_pool3_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0046 : BasePool := (.leaf ⟨((-4699, -800, 868), (-32,
    -3475,
    -3376), (1180, -3280,
    3365)), 4, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0047 : BasePool := (.leaf ⟨((-4435, 520, -1880), (-296,
    -4795,
    -628), (-1928, -460, 4421)),
    4, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0048 : BasePool := (.node gPool1p3_pool3_part_0046
    gPool1p3_pool3_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0049 : BasePool := (.leaf ⟨((-3077, 3740, -136), (2980,
    2555,
    2840), (2264, 1720, -3923)),
    4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0050 : BasePool := (.leaf ⟨((-2405, 620, 4160), (3476,
    -2405,
    2368), (2368, 4160, 749)), 4, 2, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0051 : BasePool := (.node gPool1p3_pool3_part_0049
    gPool1p3_pool3_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0052 : BasePool := (.node gPool1p3_pool3_part_0048
    gPool1p3_pool3_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0053 : BasePool := (.leaf ⟨((4403, 1360, -1496), (2000,
    -2405,
    3700), (296, -3980, -2747)),
    4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0054 : BasePool := (.leaf ⟨((-805, 4480, 1660), (3424,
    1715,
    -2968), (-3332, 680, -3451)), 4, 2,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0055 : BasePool := (.node gPool1p3_pool3_part_0053
    gPool1p3_pool3_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0056 : BasePool := (.leaf ⟨((493, -4720, -976), (-1360,
    805,
    -4580), (4624, 740, -1243)), 4, 2,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0057 : BasePool := (.leaf ⟨((-1915, 4420, 520), (2236,
    1445,
    -4048), (-3848, -1360, -2611)), 4, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0058 : BasePool := (.node gPool1p3_pool3_part_0056
    gPool1p3_pool3_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0059 : BasePool := (.node gPool1p3_pool3_part_0055
    gPool1p3_pool3_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0060 : BasePool := (.node gPool1p3_pool3_part_0052
    gPool1p3_pool3_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0061 : BasePool := (.node gPool1p3_pool3_part_0045
    gPool1p3_pool3_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0062 : BasePool := (.node gPool1p3_pool3_part_0030
    gPool1p3_pool3_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0063 : BasePool := (.leaf ⟨((-2245, 3820, 1960), (-4204,
    -2405,
    -128), (872, -1760, 4429)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0064 : BasePool := (.leaf ⟨((-1811, -640, 4448), (4352,
    -1445,
    1564),
    (1120, 4580, 1115)), 4, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0065 : BasePool := (.node gPool1p3_pool3_part_0063
    gPool1p3_pool3_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0066 : BasePool := (.leaf ⟨((3869, 220, 2908), (-308, 4835,
    44),
    (-2900, -220, 3875)), 4, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0067 : BasePool := (.leaf ⟨((-4091, 200, 2588), (-2488,
    1075,
    -4016), (-740,
    -4720, -805)), 4, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0068 : BasePool := (.node gPool1p3_pool3_part_0066
    gPool1p3_pool3_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0069 : BasePool := (.node gPool1p3_pool3_part_0065
    gPool1p3_pool3_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0070 : BasePool := (.leaf ⟨((-179, -4000, -2728), (128,
    2725,
    -4004), (4840, -220, 5)), 4, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0071 : BasePool := (.leaf ⟨((-955, 3880, 2740), (-4216,
    595,
    -2312),
    (-2188, -2840, 3259)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0072 : BasePool := (.node gPool1p3_pool3_part_0070
    gPool1p3_pool3_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0073 : BasePool := (.leaf ⟨((-1445, 4580, -640), (-1564,
    -1115,
    -4448), (-4352, -1120, 1811)), 4, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0074 : BasePool := (.leaf ⟨((2125, -1720, -4000), (-4216,
    -1925,
    -1412), (-1088, 4100, -2341)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0075 : BasePool := (.node gPool1p3_pool3_part_0073
    gPool1p3_pool3_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0076 : BasePool := (.node gPool1p3_pool3_part_0072
    gPool1p3_pool3_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0077 : BasePool := (.node gPool1p3_pool3_part_0069
    gPool1p3_pool3_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0078 : BasePool := (.leaf ⟨((4421, 1972,
    -200), (1780, -4165, -1720), (-872, 1496, -4525)), 4, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0079 : BasePool := (.leaf ⟨((-539, 4352, 2060),
    (-800, -2125, 4280), (4748, 136, 955)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0080 : BasePool := (.node gPool1p3_pool3_part_0078
    gPool1p3_pool3_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0081 : BasePool := (.leaf ⟨((-4835, -220, -220),
    (308, -3869, -2900), (-44, -2908, 3875)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0082 : BasePool := (.leaf ⟨((4189, -1852, 1580), (1460,
    -605, -4580), (1948, 4436, 35)), 4, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0083 : BasePool := (.node gPool1p3_pool3_part_0081
    gPool1p3_pool3_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0084 : BasePool := (.node gPool1p3_pool3_part_0080
    gPool1p3_pool3_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0085 : BasePool := (.leaf ⟨((-635, 2180, 4280),
    (-1148, -4261, 2000), (4664, -752, 1075)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0086 : BasePool := (.leaf ⟨((4195, -1060, 2180), (812,
    -3491, -3260), (2284, 3188, -2845)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0087 : BasePool := (.node gPool1p3_pool3_part_0085
    gPool1p3_pool3_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0088 : BasePool := (.leaf ⟨((-2333, 4244, 140),
    (-3644, -2083, 2420), (2180, 1060, 4195)), 4, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0089 : BasePool := (.leaf ⟨((1627, 464, -4540), (-1136,
    -4627, -880), (-4420, 1360, -1445)), 4, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0090 : BasePool := (.node gPool1p3_pool3_part_0088
    gPool1p3_pool3_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0091 : BasePool := (.node gPool1p3_pool3_part_0087
    gPool1p3_pool3_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0092 : BasePool := (.node gPool1p3_pool3_part_0084
    gPool1p3_pool3_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0093 : BasePool := (.node gPool1p3_pool3_part_0077
    gPool1p3_pool3_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0094 : BasePool := (.leaf ⟨((-173, 2264, 4280), (-1736,
    -4027,
    2060), (4520, -1460, 955)), 4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0095 : BasePool := (.leaf ⟨((4645, -1060, -880), (548,
    4261,
    -2240), (1264, 2048, 4205)), 4, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0096 : BasePool := (.node gPool1p3_pool3_part_0094
    gPool1p3_pool3_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0097 : BasePool := (.leaf ⟨((3805, -2980, -340), (2740,
    3677,
    -1564), (1220, 1036, 4573)), 4, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0098 : BasePool := (.leaf ⟨((4805,
    340, 520), (-620, 2363, 4184), (40, -4216, 2387)), 4, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0099 : BasePool := (.node gPool1p3_pool3_part_0097
    gPool1p3_pool3_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0100 : BasePool := (.node gPool1p3_pool3_part_0096
    gPool1p3_pool3_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0101 : BasePool := (.leaf ⟨((-1115, -1564, 4448), (4580,
    -1445, 640), (1120, 4352, 1811)), 4, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0102 : BasePool := (.leaf ⟨((-925,
    -476, 4732), (-3220, -3485, -980), (3500, -3332, 349)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0103 : BasePool := (.node gPool1p3_pool3_part_0101
    gPool1p3_pool3_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0104 : BasePool := (.leaf ⟨((2125,
    1088, -4216), (-800, 4709, 812), (4280, 340, 2245)), 4, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0105 : BasePool := (.leaf ⟨((-4475, -1852,
    -136), (700, -2011, 4352), (-1720, 4000, 2125)), 4, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0106 : BasePool := (.node gPool1p3_pool3_part_0104
    gPool1p3_pool3_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0107 : BasePool := (.node gPool1p3_pool3_part_0103
    gPool1p3_pool3_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0108 : BasePool := (.node gPool1p3_pool3_part_0100
    gPool1p3_pool3_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0109 : BasePool := (.leaf ⟨((1955, -2924, -3332), (-2180,
    -3805, 2060), (-3860, 668, -2851)), 4, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0110 : BasePool := (.leaf ⟨((3995, -2720, 340), (2240,
    2893,
    -3176), (1580, 2776, 3643)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0111 : BasePool := (.node gPool1p3_pool3_part_0109
    gPool1p3_pool3_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0112 : BasePool := (.leaf ⟨((-2875, 724, 3832), (3220,
    -2245,
    2840), (2200, 4232, 851)), 4, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0113 : BasePool := (.leaf ⟨((-3365,
    2912, 1916), (-2720, -3859, 1088), (2180, -320, 4315)), 4, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0114 : BasePool := (.node gPool1p3_pool3_part_0112
    gPool1p3_pool3_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0115 : BasePool := (.node gPool1p3_pool3_part_0111
    gPool1p3_pool3_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0116 : BasePool := (.leaf ⟨((3685, -1108, -2944), (1580,
    -3269, 3208), (-2720, -3400, -2125)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0117 : BasePool := (.leaf ⟨((4525, 1256, -1192), (-1720,
    2875,
    -3500), (-200, 3692, 3131)), 4, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0118 : BasePool := (.node gPool1p3_pool3_part_0116
    gPool1p3_pool3_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0119 : BasePool := (.leaf ⟨((-4165, -1496, 1972), (520,
    3245,
    3560), (-2420, 3272, -2629)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0120 : BasePool := (.leaf ⟨((355,
    -1516, -4588), (-2620, 3805, -1460), (4060, 2588, -541)), 4, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0121 : BasePool := (.node gPool1p3_pool3_part_0119
    gPool1p3_pool3_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0122 : BasePool := (.node gPool1p3_pool3_part_0118
    gPool1p3_pool3_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0123 : BasePool := (.node gPool1p3_pool3_part_0115
    gPool1p3_pool3_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0124 : BasePool := (.node gPool1p3_pool3_part_0108
    gPool1p3_pool3_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0125 : BasePool := (.node gPool1p3_pool3_part_0093
    gPool1p3_pool3_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0126 : BasePool := (.node gPool1p3_pool3_part_0062
    gPool1p3_pool3_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0127 : BasePool := (.leaf ⟨((-2075, 3824, 2132), (-3280,
    205,
    -3560), (-2900, -2968,
    2501)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0128 : BasePool := (.leaf ⟨((4445, -212, -1916), (-740,
    4259,
    -2188), (1780, 2300, 3875)),
    4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0129 : BasePool := (.node gPool1p3_pool3_part_0127
    gPool1p3_pool3_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0130 : BasePool := (.leaf ⟨((-35, 4676, 1268), (3220, -925,
    3500), (3620, 868, -3101)), 4,
    5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0131 : BasePool := (.leaf ⟨((-4195, 2380, 460), (1340,
    3043,
    -3524), (-2020, -2924, -3293)), 4, 6, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0132 : BasePool := (.node gPool1p3_pool3_part_0130
    gPool1p3_pool3_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0133 : BasePool := (.node gPool1p3_pool3_part_0129
    gPool1p3_pool3_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0134 : BasePool := (.leaf ⟨((595, -3400, -3400), (-3880,
    -2363, 1684), (-2840, 2516, -3013)),
    4, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0135 : BasePool := (.leaf ⟨((-4195, 1060, -2180), (2420,
    2083,
    -3644), (140, -4244, -2333)), 4, 6,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0136 : BasePool := (.node gPool1p3_pool3_part_0134
    gPool1p3_pool3_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0137 : BasePool := (.leaf ⟨((-2555, -2980, 2840), (-3740,
    3077, -136), (-1720, -2264, -3923)), 4,
    6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0138 : BasePool := (.leaf ⟨((-3805, 1516, -2588), (2620,
    -355,
    -4060), (-1460, -4588, -541)), 4, 6,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0139 : BasePool := (.node gPool1p3_pool3_part_0137
    gPool1p3_pool3_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0140 : BasePool := (.node gPool1p3_pool3_part_0136
    gPool1p3_pool3_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0141 : BasePool := (.node gPool1p3_pool3_part_0133
    gPool1p3_pool3_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0142 : BasePool := (.leaf ⟨((-4805, -40, 620), (520, 2387,
    4184), (-340, 4216,
    -2363)), 4, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0143 : BasePool := (.leaf ⟨((355, -4060, -2620), (2740,
    2333,
    -3244), (3980, -1244,
    2467)), 4, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0144 : BasePool := (.node gPool1p3_pool3_part_0142
    gPool1p3_pool3_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0145 : BasePool := (.leaf ⟨((4795, 296, -628), (-520, 4435,
    -1880), (460, 1928,
    4421)), 4, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0146 : BasePool := (.leaf ⟨((1955, -4148, 1564), (-3740,
    -2461, -1852), (2380, -460,
    -4195)), 4, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0147 : BasePool := (.node gPool1p3_pool3_part_0145
    gPool1p3_pool3_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0148 : BasePool := (.node gPool1p3_pool3_part_0144
    gPool1p3_pool3_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0149 : BasePool := (.leaf ⟨((-3995, -1708, 2144), (340,
    -4069,
    -2608),
    (2720, -2000, 3475)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0150 : BasePool := (.leaf ⟨((2907, 0, 3876), (0, -4845, 0),
    (3876, 0,
    -2907)), 0, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0151 : BasePool := (.node gPool1p3_pool3_part_0149
    gPool1p3_pool3_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0152 : BasePool := (.leaf ⟨((3825, -2550, -1530), (-1530,
    -3825, 2550), (-2550,
    -1530, -3825)), 0, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0153 : BasePool := (.leaf ⟨((-4845, 0, 0), (0, 4275, 2280),
    (0, 2280, -4275)), 0,
    0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0154 : BasePool := (.node gPool1p3_pool3_part_0152
    gPool1p3_pool3_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0155 : BasePool := (.node gPool1p3_pool3_part_0151
    gPool1p3_pool3_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0156 : BasePool := (.node gPool1p3_pool3_part_0148
    gPool1p3_pool3_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0157 : BasePool := (.node gPool1p3_pool3_part_0141
    gPool1p3_pool3_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0158 : BasePool := (.leaf ⟨((-3553, 646, 3230), (3230,
    1615,
    3230),
    (-646, 4522, -1615)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0159 : BasePool := (.leaf ⟨((-3553, 646, -3230), (3230,
    1615,
    -3230), (646,
    -4522, -1615)), 4, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0160 : BasePool := (.node gPool1p3_pool3_part_0158
    gPool1p3_pool3_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0161 : BasePool := (.leaf ⟨((-3553, 3230, -646), (-646,
    -1615,
    -4522),
    (-3230, -3230, 1615)), 1, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0162 : BasePool := (.leaf ⟨((-4275, 1824, 1368), (0, -2907,
    3876), (2280,
    3420, 2565)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0163 : BasePool := (.node gPool1p3_pool3_part_0161
    gPool1p3_pool3_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0164 : BasePool := (.node gPool1p3_pool3_part_0160
    gPool1p3_pool3_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0165 : BasePool := (.leaf ⟨((2565, -3876, 1368), (3420,
    2907,
    1824),
    (-2280, 0, 4275)), 0, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0166 : BasePool := (.leaf ⟨((2565, 228, 4104), (-3420,
    -2565,
    2280), (2280,
    -4104, -1197)), 0, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0167 : BasePool := (.node gPool1p3_pool3_part_0165
    gPool1p3_pool3_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0168 : BasePool := (.leaf ⟨((3995, -1360, -2380), (-2720,
    -1445, -3740),
    (340, 4420, -1955)), 1, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0169 : BasePool := (.leaf ⟨((1955, 4420, 340), (-3740,
    1445,
    2720), (2380,
    -1360, 3995)), 4, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0170 : BasePool := (.node gPool1p3_pool3_part_0168
    gPool1p3_pool3_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0171 : BasePool := (.node gPool1p3_pool3_part_0167
    gPool1p3_pool3_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0172 : BasePool := (.node gPool1p3_pool3_part_0164
    gPool1p3_pool3_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0173 : BasePool := (.leaf ⟨((3519, 2958, -1530), (-2550,
    3825, 1530), (2142, -306, 4335)), 0, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0174 : BasePool := (.leaf ⟨((4165, 680, -2380), (680, 4165,
    2380), (2380, -2380, 3485)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0175 : BasePool := (.node gPool1p3_pool3_part_0173
    gPool1p3_pool3_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0176 : BasePool := (.leaf ⟨((-3363, -3420, 684), (-684,
    -285,
    -4788), (3420, -3420, -285)), 0, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0177 : BasePool := (.leaf ⟨((285, 3420, 3420), (-4788,
    -285,
    684),
    (684, -3420, 3363)), 0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0178 : BasePool := (.node gPool1p3_pool3_part_0176
    gPool1p3_pool3_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0179 : BasePool := (.node gPool1p3_pool3_part_0175
    gPool1p3_pool3_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0180 : BasePool := (.leaf ⟨((2125, -2720, -3400), (-2720,
    2125,
    -3400), (3400, 3400, -595)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0181 : BasePool := (.leaf ⟨((-3995, -340, -2720), (-2380,
    -1955, 3740),
    (-1360, 4420, 1445)), 3, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0182 : BasePool := (.node gPool1p3_pool3_part_0180
    gPool1p3_pool3_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0183 : BasePool := (.leaf ⟨((2565, -3876, -1368), (3420,
    2907,
    -1824), (2280, 0, 4275)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0184 : BasePool := (.leaf ⟨((-2907, 3876, 0), (-3420,
    -2565,
    -2280),
    (-1824, -1368, 4275)), 0, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0185 : BasePool := (.node gPool1p3_pool3_part_0183
    gPool1p3_pool3_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0186 : BasePool := (.node gPool1p3_pool3_part_0182
    gPool1p3_pool3_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0187 : BasePool := (.node gPool1p3_pool3_part_0179
    gPool1p3_pool3_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0188 : BasePool := (.node gPool1p3_pool3_part_0172
    gPool1p3_pool3_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0189 : BasePool := (.node gPool1p3_pool3_part_0157
    gPool1p3_pool3_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0190 : BasePool := (.leaf ⟨((1071,
    -2550, -3978), (-1122, 3825, -2754), (4590, 1530, 255)), 0, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0191 : BasePool := (.leaf ⟨((1955, 340,
    -4420), (2380, 3995, 1360), (3740, -2720, 1445)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0192 : BasePool := (.node gPool1p3_pool3_part_0190
    gPool1p3_pool3_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0193 : BasePool := (.leaf ⟨((-3825, -2550,
    1530), (-1122, -1071, -4590), (2754, -3978, 255)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0194 : BasePool := (.leaf ⟨((-2945, 3610, 1330),
    (-2090, -95, -4370), (-3230, -3230, 1615)), 1, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0195 : BasePool := (.node gPool1p3_pool3_part_0193
    gPool1p3_pool3_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0196 : BasePool := (.node gPool1p3_pool3_part_0192
    gPool1p3_pool3_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0197 : BasePool := (.leaf ⟨((-3995,
    2380, 1360), (-340, 1955, -4420), (-2720, -3740, -1445)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0198 : BasePool := (.leaf ⟨((-2565, -3420,
    -2280), (228, 2565, -4104), (4104, -2280, -1197)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0199 : BasePool := (.node gPool1p3_pool3_part_0197
    gPool1p3_pool3_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0200 : BasePool := (.leaf ⟨((-3519,
    -2142, 2550), (-1530, 4335, 1530), (-2958, 306, -3825)), 0, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0201 : BasePool := (.leaf ⟨((495, 1470,
    4590), (690, 4545, -1530), (-4770, 810, 255)), 0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0202 : BasePool := (.node gPool1p3_pool3_part_0200
    gPool1p3_pool3_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0203 : BasePool := (.node gPool1p3_pool3_part_0199
    gPool1p3_pool3_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0204 : BasePool := (.node gPool1p3_pool3_part_0196
    gPool1p3_pool3_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0205 : BasePool := (.leaf ⟨((-3825, -2550, -1530), (-150,
    2655, -4050), (2970, -3150, -2175)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0206 : BasePool := (.leaf ⟨((1905, -4410, -630), (-630,
    -945,
    4710), (-4410, -1770, -945)), 0, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0207 : BasePool := (.node gPool1p3_pool3_part_0205
    gPool1p3_pool3_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0208 : BasePool := (.leaf ⟨((3553, -2546, 2090), (646,
    3553,
    3230), (-3230, -2090, 2945)), 2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0209 : BasePool := (.leaf ⟨((-1615, -3230, 3230), (-1558,
    -2831, -3610), (4294, -2242, -95)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0210 : BasePool := (.node gPool1p3_pool3_part_0208
    gPool1p3_pool3_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0211 : BasePool := (.node gPool1p3_pool3_part_0207
    gPool1p3_pool3_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0212 : BasePool := (.leaf ⟨((2945, -3686, -1102), (-3230,
    -1615, -3230), (2090, 2698, -3439)), 3, 6, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0213 : BasePool := (.leaf ⟨((-2669, 1360, -3808), (-1360,
    3995, 2380), (3808, 2380, -1819)), 2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0214 : BasePool := (.node gPool1p3_pool3_part_0212
    gPool1p3_pool3_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0215 : BasePool := (.leaf ⟨((255, 4590, 1530), (-3978,
    1071,
    -2550), (-2754, -1122, 3825)), 0, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0216 : BasePool := (.leaf ⟨((817, 4294, 2090), (494, 2033,
    -4370), (-4750, 950, -95)), 2, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0217 : BasePool := (.node gPool1p3_pool3_part_0215
    gPool1p3_pool3_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0218 : BasePool := (.node gPool1p3_pool3_part_0214
    gPool1p3_pool3_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0219 : BasePool := (.node gPool1p3_pool3_part_0211
    gPool1p3_pool3_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0220 : BasePool := (.node gPool1p3_pool3_part_0204
    gPool1p3_pool3_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0221 : BasePool := (.leaf ⟨((-4655, -950, 950), (190,
    -3857,
    -2926), (1330, -2774, 3743)),
    2, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0222 : BasePool := (.leaf ⟨((-3743, -2926, 950), (-2774,
    3857,
    950), (-1330, 190, -4655)), 4, 4, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0223 : BasePool := (.node gPool1p3_pool3_part_0221
    gPool1p3_pool3_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0224 : BasePool := (.leaf ⟨((-2385, -3930, -1530), (4170,
    -1935, -1530), (630, -2070, 4335)), 0, 0,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0225 : BasePool := (.leaf ⟨((1905, -3150, -3150), (3150,
    3375,
    -1470), (3150, -1470, 3375)), 0, 0, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0226 : BasePool := (.node gPool1p3_pool3_part_0224
    gPool1p3_pool3_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0227 : BasePool := (.node gPool1p3_pool3_part_0223
    gPool1p3_pool3_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0228 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (630,
    -2385,
    4170), (2070, 3930, 1935)), 0,
    0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0229 : BasePool := (.leaf ⟨((-945, -1770, 4410), (4710,
    -945,
    630), (630, 4410, 1905)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0230 : BasePool := (.node gPool1p3_pool3_part_0228
    gPool1p3_pool3_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0231 : BasePool := (.leaf ⟨((-1615, 3230, -3230), (-2698,
    -3439, -2090), (-3686, 1102, 2945)), 2, 1, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0232 : BasePool := (.leaf ⟨((-4165, 884, 2312), (2380, 187,
    4216), (680, 4760, -595)), 1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0233 : BasePool := (.node gPool1p3_pool3_part_0231
    gPool1p3_pool3_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0234 : BasePool := (.node gPool1p3_pool3_part_0230
    gPool1p3_pool3_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0235 : BasePool := (.node gPool1p3_pool3_part_0227
    gPool1p3_pool3_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0236 : BasePool := (.leaf ⟨((4403, 680, -1904), (1496,
    -4165,
    1972), (-1360, -2380, -3995)),
    2, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0237 : BasePool := (.leaf ⟨((2655, 2550, 3150), (-150,
    3825,
    -2970), (-4050, 1530, 2175)), 0, 0, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0238 : BasePool := (.node gPool1p3_pool3_part_0236
    gPool1p3_pool3_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0239 : BasePool := (.leaf ⟨((2145, 3330, -2790), (990,
    2655,
    3930), (4230, -2310, 495)), 0, 0, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0240 : BasePool := (.leaf ⟨((595, -4760, -680), (-3400,
    -901,
    3332), (-3400, 68, -3451)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0241 : BasePool := (.node gPool1p3_pool3_part_0239
    gPool1p3_pool3_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0242 : BasePool := (.node gPool1p3_pool3_part_0238
    gPool1p3_pool3_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0243 : BasePool := (.leaf ⟨((-3105, 3390, 1530), (-1230,
    945,
    -4590), (-3510, -3330, 255)), 0, 0,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0244 : BasePool := (.leaf ⟨((1729, -1178, -4370), (-190,
    4655,
    -1330), (4522, 646, 1615)), 1, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0245 : BasePool := (.node gPool1p3_pool3_part_0243
    gPool1p3_pool3_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0246 : BasePool := (.leaf ⟨((2527, 2014, 3610), (3914,
    -2527,
    -1330), (1330, 3610, -2945)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0247 : BasePool := (.leaf ⟨((3743, -1330, -2774), (-950,
    -4655, 950), (-2926, -190, -3857)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0248 : BasePool := (.node gPool1p3_pool3_part_0246
    gPool1p3_pool3_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0249 : BasePool := (.node gPool1p3_pool3_part_0245
    gPool1p3_pool3_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0250 : BasePool := (.node gPool1p3_pool3_part_0242
    gPool1p3_pool3_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0251 : BasePool := (.node gPool1p3_pool3_part_0235
    gPool1p3_pool3_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0252 : BasePool := (.node gPool1p3_pool3_part_0220
    gPool1p3_pool3_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0253 : BasePool := (.node gPool1p3_pool3_part_0189
    gPool1p3_pool3_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0254 : BasePool := (.node gPool1p3_pool3_part_0126
    gPool1p3_pool3_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0255 : BasePool := (.leaf ⟨((2945, -3838, -266), (-3610,
    -2641,
    -1862), (1330, 1330, -4465)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0256 : BasePool := (.leaf ⟨((3451, -3400, -68), (-680,
    -595,
    -4760),
    (3332, 3400, -901)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0257 : BasePool := (.node gPool1p3_pool3_part_0255
    gPool1p3_pool3_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0258 : BasePool := (.leaf ⟨((4095, 1890, 1770), (-1170,
    4305,
    -1890),
    (-2310, 1170, 4095)), 0, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0259 : BasePool := (.leaf ⟨((-3077, 136, 3740), (-3400,
    -2125,
    -2720), (1564,
    -4352, 1445)), 2, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0260 : BasePool := (.node gPool1p3_pool3_part_0258
    gPool1p3_pool3_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0261 : BasePool := (.node gPool1p3_pool3_part_0257
    gPool1p3_pool3_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0262 : BasePool := (.leaf ⟨((4403, 1360, 1496), (1904,
    -3995,
    -1972), (680, 2380, -4165)), 3, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0263 : BasePool := (.leaf ⟨((4165, 680, 2380), (-2312,
    -595,
    4216),
    (884, -4760, -187)), 3, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0264 : BasePool := (.node gPool1p3_pool3_part_0262
    gPool1p3_pool3_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0265 : BasePool := (.leaf ⟨((-221, -4420, -1972), (340,
    1955,
    -4420),
    (4828, -340, 221)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0266 : BasePool := (.leaf ⟨((-2405, -3980, -1360), (620,
    -1885, 4420), (-4160,
    2020, 1445)), 2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0267 : BasePool := (.node gPool1p3_pool3_part_0265
    gPool1p3_pool3_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0268 : BasePool := (.node gPool1p3_pool3_part_0264
    gPool1p3_pool3_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0269 : BasePool := (.node gPool1p3_pool3_part_0261
    gPool1p3_pool3_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0270 : BasePool := (.leaf ⟨((3825, 2550, -1530), (2466,
    -4113,
    -690), (-1662, -234, -4545)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0271 : BasePool := (.leaf ⟨((4095, 450, 2550), (450, 4575,
    -1530),
    (-2550, 1530, 3825)), 0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0272 : BasePool := (.node gPool1p3_pool3_part_0270
    gPool1p3_pool3_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0273 : BasePool := (.leaf ⟨((-3825, -2550, -1530), (2550,
    -4095,
    450), (-1530, -450, 4575)), 0, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0274 : BasePool := (.leaf ⟨((2033, 494, 4370), (4294, 817,
    -2090),
    (-950, 4750, -95)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0275 : BasePool := (.node gPool1p3_pool3_part_0273
    gPool1p3_pool3_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0276 : BasePool := (.node gPool1p3_pool3_part_0272
    gPool1p3_pool3_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0277 : BasePool := (.leaf ⟨((1729, -1178, 4370), (-190,
    4655,
    1330), (-4522, -646, 1615)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0278 : BasePool := (.leaf ⟨((-3805, -340, -2980), (-1460,
    -3995,
    2320), (-2620, 2720, 3035)), 1, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0279 : BasePool := (.node gPool1p3_pool3_part_0277
    gPool1p3_pool3_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0280 : BasePool := (.leaf ⟨((2845, -3260, -2180), (3740,
    1445,
    2720), (-1180, -3280, 3365)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0281 : BasePool := (.leaf ⟨((-2405, -2420, -3440), (3820,
    -2915,
    -620), (-1760, -3020, 3355)), 1, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0282 : BasePool := (.node gPool1p3_pool3_part_0280
    gPool1p3_pool3_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0283 : BasePool := (.node gPool1p3_pool3_part_0279
    gPool1p3_pool3_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0284 : BasePool := (.node gPool1p3_pool3_part_0276
    gPool1p3_pool3_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0285 : BasePool := (.node gPool1p3_pool3_part_0269
    gPool1p3_pool3_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0286 : BasePool := (.leaf ⟨((-845,
    4000, -2600), (4000, -845, -2600), (-2600, -2600, -3155)), 1, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0287 : BasePool := (.leaf ⟨((955, -2060,
    -4280), (-2740, -3805, 1220), (-3880, 2180, -1915)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0288 : BasePool := (.node gPool1p3_pool3_part_0286
    gPool1p3_pool3_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0289 : BasePool := (.leaf ⟨((3035,
    2720, 2620), (-2320, 3995, -1460), (-2980, -340, 3805)), 2, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0290 : BasePool := (.leaf ⟨((3365, 2720,
    -2180), (3280, -1445, 3260), (1180, -3740, -2845)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0291 : BasePool := (.node gPool1p3_pool3_part_0289
    gPool1p3_pool3_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0292 : BasePool := (.node gPool1p3_pool3_part_0288
    gPool1p3_pool3_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0293 : BasePool := (.leaf ⟨((-2845, 3260, -2180), (3740,
    1445,
    -2720), (-1180, -3280, -3365)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0294 : BasePool := (.leaf ⟨((2075, -4000, 1780), (-3280,
    -2725, -2300), (2900, -220, -3875)), 2, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0295 : BasePool := (.node gPool1p3_pool3_part_0293
    gPool1p3_pool3_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0296 : BasePool := (.leaf ⟨((2915, -3820, -620), (-2420,
    -2405, 3440), (-3020, -1760, -3355)), 2, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0297 : BasePool := (.leaf ⟨((-1925, 4100, 1720), (-4220,
    -2275, 700), (1400, -1220, 4475)), 3, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0298 : BasePool := (.node gPool1p3_pool3_part_0296
    gPool1p3_pool3_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0299 : BasePool := (.node gPool1p3_pool3_part_0295
    gPool1p3_pool3_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0300 : BasePool := (.node gPool1p3_pool3_part_0292
    gPool1p3_pool3_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0301 : BasePool := (.leaf ⟨((-2405, -3820, -1760), (-2420,
    2915, -3020), (3440, -620,
    -3355)), 3, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0302 : BasePool := (.leaf ⟨((-2845, 3700, -1300), (-1300,
    -2405, -4000), (-3700, -2000,
    2405)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0303 : BasePool := (.node gPool1p3_pool3_part_0301
    gPool1p3_pool3_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0304 : BasePool := (.leaf ⟨((605, -3020, -3740), (-1580,
    -3685, 2720), (-4540, 880,
    -1445)), 4, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0305 : BasePool := (.leaf ⟨((3485, 2380, 2380), (-3220,
    3355,
    1360), (-980, -2560, 3995)),
    4, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0306 : BasePool := (.node gPool1p3_pool3_part_0304
    gPool1p3_pool3_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0307 : BasePool := (.node gPool1p3_pool3_part_0303
    gPool1p3_pool3_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0308 : BasePool := (.leaf ⟨((-4645, 640, -1220), (1360,
    1445,
    -4420), (-220, -4580,
    -1565)), 4, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0309 : BasePool := (.leaf ⟨((-3279, 1530, 3222), (3330,
    -255,
    3510), (1278, 4590, -879)),
    0, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0310 : BasePool := (.node gPool1p3_pool3_part_0308
    gPool1p3_pool3_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0311 : BasePool := (.leaf ⟨((-1935, -2070, 3930), (-4254,
    2097, -990), (-1278, -3846,
    -2655)), 0, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0312 : BasePool := (.leaf ⟨((-3825, -150, 2970), (306,
    -4833,
    150), (2958, 306, 3825)), 0,
    4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0313 : BasePool := (.node gPool1p3_pool3_part_0311
    gPool1p3_pool3_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0314 : BasePool := (.node gPool1p3_pool3_part_0310
    gPool1p3_pool3_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0315 : BasePool := (.node gPool1p3_pool3_part_0307
    gPool1p3_pool3_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0316 : BasePool := (.node gPool1p3_pool3_part_0300
    gPool1p3_pool3_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0317 : BasePool := (.node gPool1p3_pool3_part_0285
    gPool1p3_pool3_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0318 : BasePool := (.leaf ⟨((-3519, -3258, -690), (-2958,
    3519, -1530), (1530, -690, -4545)), 0, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0319 : BasePool := (.leaf ⟨((3825, -1122, 2754), (2970,
    1215,
    -3630), (150, 4554, 1647)), 0, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0320 : BasePool := (.node gPool1p3_pool3_part_0318
    gPool1p3_pool3_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0321 : BasePool := (.leaf ⟨((-1905, -3150, 3150), (-4410,
    849,
    -1818), (630, -3582, -3201)), 0, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0322 : BasePool := (.leaf ⟨((3105, -1230, 3510), (810,
    -4239,
    -2202),
    (3630, 1998, -2511)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0323 : BasePool := (.node gPool1p3_pool3_part_0321
    gPool1p3_pool3_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0324 : BasePool := (.node gPool1p3_pool3_part_0320
    gPool1p3_pool3_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0325 : BasePool := (.leaf ⟨((3825, 2754, -1122), (-150,
    -1647, -4554), (-2970, 3630, -1215)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0326 : BasePool := (.leaf ⟨((-2385, -1530, 3930), (630,
    4335,
    2070), (-4170, 1530, -1935)), 0, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0327 : BasePool := (.node gPool1p3_pool3_part_0325
    gPool1p3_pool3_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0328 : BasePool := (.leaf ⟨((-3105, -810, 3630), (-2070,
    4305,
    -810), (-3090, -2070, -3105)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0329 : BasePool := (.leaf ⟨((3485, -2380, -2380), (3220,
    3355,
    1360), (980, -2560, 3995)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0330 : BasePool := (.node gPool1p3_pool3_part_0328
    gPool1p3_pool3_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0331 : BasePool := (.node gPool1p3_pool3_part_0327
    gPool1p3_pool3_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0332 : BasePool := (.node gPool1p3_pool3_part_0324
    gPool1p3_pool3_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0333 : BasePool := (.leaf ⟨((-4795, 680, 140),
    (-520, -4165, 2420), (460, 2380, 4195)), 1, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0334 : BasePool := (.leaf ⟨((-3475, -3280, 800), (2000,
    -1075, 4280), (-2720, 3400, 2125)), 1, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0335 : BasePool := (.node gPool1p3_pool3_part_0333
    gPool1p3_pool3_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0336 : BasePool := (.leaf ⟨((2995, 1120, 3640), (1120,
    -4685, 520), (3640, 520, -3155)), 1, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0337 : BasePool := (.leaf ⟨((3875, -220, 2900), (2300,
    -2725,
    -3280), (1780, 4000, -2075)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0338 : BasePool := (.node gPool1p3_pool3_part_0336
    gPool1p3_pool3_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0339 : BasePool := (.node gPool1p3_pool3_part_0335
    gPool1p3_pool3_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0340 : BasePool := (.leaf ⟨((-3805, -2980, 340),
    (-2620, 3035, -2720), (1460, -2320, -3995)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0341 : BasePool := (.leaf ⟨((-2245, -3820, 1960),
    (-3220, 35, -3620), (2840, -2980, -2555)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0342 : BasePool := (.node gPool1p3_pool3_part_0340
    gPool1p3_pool3_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0343 : BasePool := (.leaf ⟨((2395, -1540, 3920),
    (-4060, 355, 2620), (-1120, -4580, -1115)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0344 : BasePool := (.leaf ⟨((-3875, -1780, 2300), (2900,
    -2075, 3280), (-220, 4000, 2725)), 4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0345 : BasePool := (.node gPool1p3_pool3_part_0343
    gPool1p3_pool3_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0346 : BasePool := (.node gPool1p3_pool3_part_0342
    gPool1p3_pool3_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0347 : BasePool := (.node gPool1p3_pool3_part_0339
    gPool1p3_pool3_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0348 : BasePool := (.node gPool1p3_pool3_part_0332
    gPool1p3_pool3_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0349 : BasePool := (.leaf ⟨((-3685, -3020, 880), (-1580,
    605,
    -4540), (2720, -3740, -1445)), 4, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0350 : BasePool := (.leaf ⟨((-3565, -80, 3280), (3280,
    -205,
    3560), (80, 4840, 205)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0351 : BasePool := (.node gPool1p3_pool3_part_0349
    gPool1p3_pool3_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0352 : BasePool := (.leaf ⟨((1115, -4580, 1120), (-2620,
    355,
    4060), (-3920, -1540, -2395)), 4, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0353 : BasePool := (.leaf ⟨((2395, -4060, -1120), (1540,
    -355,
    4580), (-3920, -2620, 1115)), 4, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0354 : BasePool := (.node gPool1p3_pool3_part_0352
    gPool1p3_pool3_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0355 : BasePool := (.node gPool1p3_pool3_part_0351
    gPool1p3_pool3_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0356 : BasePool := (.leaf ⟨((-4805, 620, -40), (620, 4765,
    -620), (-40, -620, -4805)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0357 : BasePool := (.leaf ⟨((-595, -1640, -4520), (4760,
    -845,
    -320), (-680, -4480, 1715)), 4, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0358 : BasePool := (.node gPool1p3_pool3_part_0356
    gPool1p3_pool3_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0359 : BasePool := (.leaf ⟨((2097, -2754, -3390), (2550,
    3825,
    -1530), (3546, -1122, 3105)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0360 : BasePool := (.leaf ⟨((-4575, -450, -1530), (1494,
    417,
    -4590), (558, -4806, -255)), 0, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0361 : BasePool := (.node gPool1p3_pool3_part_0359
    gPool1p3_pool3_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0362 : BasePool := (.node gPool1p3_pool3_part_0358
    gPool1p3_pool3_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0363 : BasePool := (.node gPool1p3_pool3_part_0355
    gPool1p3_pool3_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0364 : BasePool := (.leaf ⟨((4545, -690, -1530), (234,
    -4113,
    2550), (-1662, -2466, -3825)), 0, 1,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0365 : BasePool := (.leaf ⟨((-3375, -3150, -1470), (714,
    1377,
    -4590), (3402, -3414, -495)), 0, 1, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0366 : BasePool := (.node gPool1p3_pool3_part_0364
    gPool1p3_pool3_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0367 : BasePool := (.leaf ⟨((2385, -3930, -1530), (1998,
    -495,
    4386), (-3714, -2790, 1377)), 0, 3, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0368 : BasePool := (.leaf ⟨((4671, -990, 822), (150, -2655,
    -4050), (1278, 3930, -2529)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0369 : BasePool := (.node gPool1p3_pool3_part_0367
    gPool1p3_pool3_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0370 : BasePool := (.node gPool1p3_pool3_part_0366
    gPool1p3_pool3_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0371 : BasePool := (.leaf ⟨((-3825, 2970, 150), (-1122,
    -1215,
    -4554), (-2754, -3630, 1647)), 0, 3,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0372 : BasePool := (.leaf ⟨((-1935, 1530, -4170), (4386,
    1377,
    -1530), (702, -4386, -1935)), 0, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0373 : BasePool := (.node gPool1p3_pool3_part_0371
    gPool1p3_pool3_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0374 : BasePool := (.leaf ⟨((-1071, 3978, -2550), (4578,
    1521,
    450), (1170, -2310, -4095)), 0, 4, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0375 : BasePool := (.leaf ⟨((1935, -3930, -2070), (3726,
    207,
    3090), (-2418, -2826, 3105)), 0, 4, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0376 : BasePool := (.node gPool1p3_pool3_part_0374
    gPool1p3_pool3_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0377 : BasePool := (.node gPool1p3_pool3_part_0373
    gPool1p3_pool3_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0378 : BasePool := (.node gPool1p3_pool3_part_0370
    gPool1p3_pool3_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0379 : BasePool := (.node gPool1p3_pool3_part_0363
    gPool1p3_pool3_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0380 : BasePool := (.node gPool1p3_pool3_part_0348
    gPool1p3_pool3_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0381 : BasePool := (.node gPool1p3_pool3_part_0317
    gPool1p3_pool3_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0382 : BasePool := (.leaf ⟨((4335, 2070, 630), (306, -1983,
    4410), (2142, -3906, -1905)), 0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0383 : BasePool := (.leaf ⟨((-3105, 3390, -1530), (2070,
    3231,
    2958),
    (3090, 1242, -3519)), 0, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0384 : BasePool := (.node gPool1p3_pool3_part_0382
    gPool1p3_pool3_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0385 : BasePool := (.leaf ⟨((-4095, 2322, 1146), (1770,
    945,
    4410),
    (1890, 4146, -1647)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0386 : BasePool := (.leaf ⟨((-2655, 150, -4050), (-4050,
    81,
    2658), (150,
    4842, 81)), 0, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0387 : BasePool := (.node gPool1p3_pool3_part_0385
    gPool1p3_pool3_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0388 : BasePool := (.node gPool1p3_pool3_part_0384
    gPool1p3_pool3_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0389 : BasePool := (.leaf ⟨((-3105, 198, 3714), (3630,
    1215,
    2970),
    (-810, 4686, -927)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0390 : BasePool := (.leaf ⟨((-2145, 4338, 234), (4230,
    2145,
    -990), (-990,
    -234, -4737)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0391 : BasePool := (.node gPool1p3_pool3_part_0389
    gPool1p3_pool3_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0392 : BasePool := (.leaf ⟨((4305, 2142, 594), (2070,
    -4335,
    630), (810,
    -306, -4767)), 0, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0393 : BasePool := (.leaf ⟨((945, 1230, -4590), (-630,
    4671,
    1122), (4710, 378,
    1071)), 0, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0394 : BasePool := (.node gPool1p3_pool3_part_0392
    gPool1p3_pool3_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0395 : BasePool := (.node gPool1p3_pool3_part_0391
    gPool1p3_pool3_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0396 : BasePool := (.node gPool1p3_pool3_part_0388
    gPool1p3_pool3_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0397 : BasePool := (.leaf ⟨((-4095, 1770, 1890), (450,
    3969,
    -2742),
    (-2550, -2142, -3519)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0398 : BasePool := (.leaf ⟨((2145, 990, -4230), (3330,
    2655,
    2310), (2790,
    -3930, 495)), 0, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0399 : BasePool := (.node gPool1p3_pool3_part_0397
    gPool1p3_pool3_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0400 : BasePool := (.leaf ⟨((-4305, -810, 2070), (2070,
    -3105,
    3090), (810,
    3630, 3105)), 0, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0401 : BasePool := (.leaf ⟨((3995, 1972, 1904), (2380,
    -4165,
    -680), (1360, 1496,
    -4403)), 3, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0402 : BasePool := (.node gPool1p3_pool3_part_0400
    gPool1p3_pool3_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0403 : BasePool := (.node gPool1p3_pool3_part_0399
    gPool1p3_pool3_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0404 : BasePool := (.leaf ⟨((-3485, -980, 3220), (-2380,
    3995,
    -1360),
    (-2380, -2560, -3355)), 1, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0405 : BasePool := (.leaf ⟨((3995, 1460, -2320), (340,
    3805,
    2980), (2720,
    -2620, 3035)), 1, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0406 : BasePool := (.node gPool1p3_pool3_part_0404
    gPool1p3_pool3_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0407 : BasePool := (.leaf ⟨((-2915, -3020, 2420), (-620,
    3355,
    3440),
    (-3820, 1760, -2405)), 2, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0408 : BasePool := (.leaf ⟨((2075, -3280, -2900), (4000,
    2725,
    -220), (1780,
    -2300, 3875)), 2, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0409 : BasePool := (.node gPool1p3_pool3_part_0407
    gPool1p3_pool3_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0410 : BasePool := (.node gPool1p3_pool3_part_0406
    gPool1p3_pool3_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0411 : BasePool := (.node gPool1p3_pool3_part_0403
    gPool1p3_pool3_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0412 : BasePool := (.node gPool1p3_pool3_part_0396
    gPool1p3_pool3_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0413 : BasePool := (.leaf ⟨((-3685, 880, 3020),
    (2720, -1445, 3740), (1580, 4540, 605)), 3, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0414 : BasePool := (.leaf ⟨((-5, -4840, 220), (-4840, -5,
    -220), (220, -220, -4835)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0415 : BasePool := (.node gPool1p3_pool3_part_0413
    gPool1p3_pool3_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0416 : BasePool := (.leaf ⟨((4315, -880, -2020), (-320,
    -4645,
    1340), (-2180, -1060, -4195)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0417 : BasePool := (.leaf ⟨((2875, 3500, -1720), (-3220,
    925,
    -3500), (-2200, 3220, 2875)), 4, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0418 : BasePool := (.node gPool1p3_pool3_part_0416
    gPool1p3_pool3_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0419 : BasePool := (.node gPool1p3_pool3_part_0415
    gPool1p3_pool3_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0420 : BasePool := (.leaf ⟨((3155, 3640, 520),
    (3640, -2995, -1120), (-520, 1120, -4685)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0421 : BasePool := (.leaf ⟨((-3995, 80, -2740),
    (-2720, 485, 3980), (340, 4820, -355)), 4, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0422 : BasePool := (.node gPool1p3_pool3_part_0420
    gPool1p3_pool3_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0423 : BasePool := (.leaf ⟨((945, -4590, -1230),
    (714, 1377, -4590), (4698, 714, 945)), 0, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0424 : BasePool := (.leaf ⟨((-2511, 2202, 3510), (1998,
    4239,
    -1230), (-3630, 810, -3105)), 0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0425 : BasePool := (.node gPool1p3_pool3_part_0423
    gPool1p3_pool3_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0426 : BasePool := (.node gPool1p3_pool3_part_0422
    gPool1p3_pool3_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0427 : BasePool := (.node gPool1p3_pool3_part_0419
    gPool1p3_pool3_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0428 : BasePool := (.leaf ⟨((2145, -2790,
    3330), (-1746, 2847, 3510), (-3978, -2754, 255)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0429 : BasePool := (.leaf ⟨((1647, 4146, 1890),
    (4410, -945, -1770), (-1146, 2322, -4095)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0430 : BasePool := (.node gPool1p3_pool3_part_0428
    gPool1p3_pool3_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0431 : BasePool := (.leaf ⟨((-3633, -594,
    -3150), (-2970, 2415, 2970), (1206, 4158, -2175)), 0, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0432 : BasePool := (.leaf ⟨((417, 4590, 1494),
    (4806, -255, -558), (-450, 1530, -4575)), 0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0433 : BasePool := (.node gPool1p3_pool3_part_0431
    gPool1p3_pool3_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0434 : BasePool := (.node gPool1p3_pool3_part_0430
    gPool1p3_pool3_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0435 : BasePool := (.leaf ⟨((2097, 2550,
    -3546), (2754, -3825, -1122), (-3390, -1530, -3105)), 0, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0436 : BasePool := (.leaf ⟨((3663, -3150,
    366), (-3066, -3375, 1638), (-810, -1470, -4545)), 0, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0437 : BasePool := (.node gPool1p3_pool3_part_0435
    gPool1p3_pool3_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0438 : BasePool := (.leaf ⟨((2511,
    -1998, 3630), (-2202, -4239, -810), (3510, -1230, -3105)), 0, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0439 : BasePool := (.leaf ⟨((-3375,
    -3066, -1638), (-3150, 3663, -366), (1470, 810, -4545)), 0, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0440 : BasePool := (.node gPool1p3_pool3_part_0438
    gPool1p3_pool3_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0441 : BasePool := (.node gPool1p3_pool3_part_0437
    gPool1p3_pool3_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0442 : BasePool := (.node gPool1p3_pool3_part_0434
    gPool1p3_pool3_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0443 : BasePool := (.node gPool1p3_pool3_part_0427
    gPool1p3_pool3_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0444 : BasePool := (.node gPool1p3_pool3_part_0412
    gPool1p3_pool3_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0445 : BasePool := (.leaf ⟨((4305, -1890, -1170), (810,
    -1041,
    4662), (-2070, -4338, -609)),
    0, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0446 : BasePool := (.leaf ⟨((-2145, 3330, 2790), (2790,
    3441,
    -1962), (-3330, 738, -3441)), 0, 5, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0447 : BasePool := (.node gPool1p3_pool3_part_0445
    gPool1p3_pool3_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0448 : BasePool := (.leaf ⟨((-2655, 1566, 3738), (2310,
    -3087,
    2934), (3330, 3390, 945)), 0, 5, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0449 : BasePool := (.leaf ⟨((-2145, 234, -4338), (990,
    4737,
    -234), (4230, -990, -2145)), 0, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0450 : BasePool := (.node gPool1p3_pool3_part_0448
    gPool1p3_pool3_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0451 : BasePool := (.node gPool1p3_pool3_part_0447
    gPool1p3_pool3_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0452 : BasePool := (.leaf ⟨((255, 4590, 1530), (810, -1551,
    4518), (4770, 18, -849)), 0, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0453 : BasePool := (.leaf ⟨((-2655, 3738, 1566), (-3330,
    -945,
    -3390), (-2310, -2934, 3087)), 0, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0454 : BasePool := (.node gPool1p3_pool3_part_0452
    gPool1p3_pool3_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0455 : BasePool := (.leaf ⟨((-1935, 4254, 1278), (2070,
    2097,
    -3846), (-3930, -990, -2655)), 0, 6, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0456 : BasePool := (.leaf ⟨((1819, -308, 4480), (2380,
    4165,
    -680), (-3808, 2456, 1715)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0457 : BasePool := (.node gPool1p3_pool3_part_0455
    gPool1p3_pool3_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0458 : BasePool := (.node gPool1p3_pool3_part_0454
    gPool1p3_pool3_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0459 : BasePool := (.node gPool1p3_pool3_part_0451
    gPool1p3_pool3_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0460 : BasePool := (.leaf ⟨((-251, 868, -4760), (4060,
    -2555,
    -680), (-2632, -4024, -595)),
    1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0461 : BasePool := (.leaf ⟨((-2341, 1088, 4100), (4000,
    2125,
    1720), (-1412, 4216, -1925)), 1, 4,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0462 : BasePool := (.node gPool1p3_pool3_part_0460
    gPool1p3_pool3_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0463 : BasePool := (.leaf ⟨((2221, 472, -4280), (-1400,
    -4475,
    -1220), (-4072, 1796, -1915)), 1,
    4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0464 : BasePool := (.leaf ⟨((3077, 2264, -2980), (-136,
    3923,
    2840), (3740, -1720, 2555)), 1, 4, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0465 : BasePool := (.node gPool1p3_pool3_part_0463
    gPool1p3_pool3_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0466 : BasePool := (.node gPool1p3_pool3_part_0462
    gPool1p3_pool3_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0467 : BasePool := (.leaf ⟨((3805, 2956, 508), (-1220,
    2275,
    -4100), (-2740, 3092, 2531)),
    1, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0468 : BasePool := (.leaf ⟨((805, -2240, -4220), (-4480,
    1133,
    -1456), (1660, 4144, -1883)), 1, 5,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0469 : BasePool := (.node gPool1p3_pool3_part_0467
    gPool1p3_pool3_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0470 : BasePool := (.leaf ⟨((1915, 4156, -1592), (-2180,
    -635,
    -4280), (-3880, 2408, 1619)), 1,
    5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0471 : BasePool := (.leaf ⟨((1885, -4004, 1972), (620,
    -1885,
    -4420), (4420, 1972, -221)), 1, 6, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0472 : BasePool := (.node gPool1p3_pool3_part_0470
    gPool1p3_pool3_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0473 : BasePool := (.node gPool1p3_pool3_part_0469
    gPool1p3_pool3_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0474 : BasePool := (.node gPool1p3_pool3_part_0466
    gPool1p3_pool3_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0475 : BasePool := (.node gPool1p3_pool3_part_0459
    gPool1p3_pool3_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0476 : BasePool := (.leaf ⟨((-3035, -68, -3776), (2620,
    3451,
    -2168), (2720,
    -3400, -2125)), 1, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0477 : BasePool := (.leaf ⟨((-2405, 3700, -2000), (2420,
    -667,
    -4144), (-3440,
    -3056, -1517)), 1, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0478 : BasePool := (.node gPool1p3_pool3_part_0476
    gPool1p3_pool3_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0479 : BasePool := (.leaf ⟨((2245, 4204, -872), (-3820,
    2405,
    1760), (1960,
    -128, 4429)), 1, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0480 : BasePool := (.leaf ⟨((2725, -4004, -128), (220, -5,
    4840), (-4000, -2728,
    179)), 1, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0481 : BasePool := (.node gPool1p3_pool3_part_0479
    gPool1p3_pool3_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0482 : BasePool := (.node gPool1p3_pool3_part_0478
    gPool1p3_pool3_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0483 : BasePool := (.leaf ⟨((-2555, -3740, -1720), (1892,
    731,
    -4400), (3656,
    -2992, 1075)), 2, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0484 : BasePool := (.leaf ⟨((-4061, -1148, -2380), (-2380,
    3485, 2380), (1148, 3164,
    -3485)), 2, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0485 : BasePool := (.node gPool1p3_pool3_part_0483
    gPool1p3_pool3_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0486 : BasePool := (.leaf ⟨((-4475, 700, -1720), (-1852,
    -2011, 4000), (-136, 4352,
    2125)), 2, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0487 : BasePool := (.leaf ⟨((-2363, 4216, -340), (-4184,
    -2387, -520), (-620, 40, 4805)), 2,
    1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0488 : BasePool := (.node gPool1p3_pool3_part_0486
    gPool1p3_pool3_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0489 : BasePool := (.node gPool1p3_pool3_part_0485
    gPool1p3_pool3_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0490 : BasePool := (.node gPool1p3_pool3_part_0482
    gPool1p3_pool3_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0491 : BasePool := (.leaf ⟨((3805, -1460, -2620), (-2588,
    541,
    -4060), (1516,
    4588, -355)), 2, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0492 : BasePool := (.leaf ⟨((-1715, -320, 4520), (-3232,
    -3301, -1460), (3176, -3532,
    955)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0493 : BasePool := (.node gPool1p3_pool3_part_0491
    gPool1p3_pool3_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0494 : BasePool := (.leaf ⟨((3397, 2380, 2504), (2740,
    -3995,
    80), (2104, 1360,
    -4147)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0495 : BasePool := (.leaf ⟨((3661, -2240, -2248), (-2848,
    -805, -3836), (1400, 4220,
    -1925)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0496 : BasePool := (.node gPool1p3_pool3_part_0494
    gPool1p3_pool3_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0497 : BasePool := (.node gPool1p3_pool3_part_0493
    gPool1p3_pool3_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0498 : BasePool := (.leaf ⟨((-2363, 340, -4216), (-620,
    -4805,
    -40),
    (-4184, 520, 2387)), 2, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0499 : BasePool := (.leaf ⟨((-4259, -740, -2188), (-212,
    -4445, 1916), (-2300,
    1780, 3875)), 2, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0500 : BasePool := (.node gPool1p3_pool3_part_0498
    gPool1p3_pool3_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0501 : BasePool := (.leaf ⟨((3043, -2924, -2380), (3524,
    3293,
    460), (1340,
    -2020, 4195)), 2, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0502 : BasePool := (.leaf ⟨((2021, 2672, -3500), (-4400,
    1075,
    -1720), (-172, 3896,
    2875)), 2, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0503 : BasePool := (.node gPool1p3_pool3_part_0501
    gPool1p3_pool3_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0504 : BasePool := (.node gPool1p3_pool3_part_0500
    gPool1p3_pool3_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0505 : BasePool := (.node gPool1p3_pool3_part_0497
    gPool1p3_pool3_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0506 : BasePool := (.node gPool1p3_pool3_part_0490
    gPool1p3_pool3_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0507 : BasePool := (.node gPool1p3_pool3_part_0475
    gPool1p3_pool3_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0508 : BasePool := (.node gPool1p3_pool3_part_0444
    gPool1p3_pool3_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0509 : BasePool := (.node gPool1p3_pool3_part_0381
    gPool1p3_pool3_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p3_pool3_part_0510 : BasePool := (.node gPool1p3_pool3_part_0254
    gPool1p3_pool3_part_0509)

/-- Generated certificate root. -/
noncomputable def pool3 : BasePool := gPool1p3_pool3_part_0510

theorem pool3_ok : poolValid 17 19 dirs17 dirs19 pool3 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
