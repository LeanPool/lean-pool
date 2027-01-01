/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p40 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool40` for the quad geo pool8p40 case. -/
noncomputable abbrev gPool8p40_pool40_part_0000 : BasePool := (.leaf ⟨((-5515, 6080, -5720), (8320,
    3445, -4360), (-680, -7160, -6955)), 2, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0001 : BasePool := (.leaf ⟨((-595, 8780, -4760), (3980,
    -4165, -8180), (-9160, -2380, -3245)), 2, 0, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0002 : BasePool := (.node gPool8p40_pool40_part_0000
    gPool8p40_pool40_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0003 : BasePool := (.leaf ⟨((-1305, 8490, -5130),
    (-7830, 2295, 5790), (6090, 4770, 6345)), 0, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0004 : BasePool := (.leaf ⟨((5145, 8370, 1890), (1890,
    -3255, 9270), (8370, -4410, -3255)), 0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0005 : BasePool := (.node gPool8p40_pool40_part_0003
    gPool8p40_pool40_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0006 : BasePool := (.node gPool8p40_pool40_part_0002
    gPool8p40_pool40_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0007 : BasePool := (.leaf ⟨((-6355, -7720,
    340), (7480, -6035, 2780), (-1940, 2020, 9605)), 2, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0008 : BasePool := (.leaf ⟨((-7795, 4880, 3940),
    (1280, -4915, 8620), (6140, 7220, 3205)), 2, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0009 : BasePool := (.node gPool8p40_pool40_part_0007
    gPool8p40_pool40_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0010 : BasePool := (.leaf ⟨((595, 4940, 8680),
    (1460, -8645, 4820), (9880, 980, -1235)), 3, 0, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0011 : BasePool := (.leaf ⟨((1305, -4710, 8730), (9570,
    -1719, -2358), (2610, 8658, 4281)), 0, 6, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0012 : BasePool := (.node gPool8p40_pool40_part_0010
    gPool8p40_pool40_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0013 : BasePool := (.node gPool8p40_pool40_part_0009
    gPool8p40_pool40_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0014 : BasePool := (.node gPool8p40_pool40_part_0006
    gPool8p40_pool40_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0015 : BasePool := (.leaf ⟨((-5965,
    7220, 3520), (-6380, -1595, -7540), (-4880, -6740, 5555)), 2, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0016 : BasePool := (.leaf ⟨((-4915,
    -8620, -1280), (-7220, 3205, 6140), (-4880, 3940, -7795)), 2, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0017 : BasePool := (.node gPool8p40_pool40_part_0015
    gPool8p40_pool40_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0018 : BasePool := (.leaf ⟨((-6395, -7220, 2660), (-7220,
    4435, -5320), (2660, -5320, -8045)), 2, 0, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0019 : BasePool := (.leaf ⟨((2285, 8120, 5380), (-8680,
    4205, -2660), (-4420, -4060, 8005)), 2, 0, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0020 : BasePool := (.node gPool8p40_pool40_part_0018
    gPool8p40_pool40_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0021 : BasePool := (.node gPool8p40_pool40_part_0017
    gPool8p40_pool40_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0022 : BasePool := (.leaf ⟨((5365, -7480, -3920), (-8120,
    -5845, 40), (-2320, 3160, -9205)), 3, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0023 : BasePool := (.leaf ⟨((1595, -6740, 7220), (-7540,
    -5555, -3520), (6380, -4880, -5965)), 3, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0024 : BasePool := (.node gPool8p40_pool40_part_0022
    gPool8p40_pool40_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0025 : BasePool := (.leaf ⟨((5995, 8000, 400), (-8000,
    6005,
    -200), (-400, -200, 9995)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0026 : BasePool := (.leaf ⟨((1805, 9820, -640), (9220,
    -1915, -3380), (-3440, 20, -9395)), 3, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0027 : BasePool := (.node gPool8p40_pool40_part_0025
    gPool8p40_pool40_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0028 : BasePool := (.node gPool8p40_pool40_part_0024
    gPool8p40_pool40_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0029 : BasePool := (.node gPool8p40_pool40_part_0021
    gPool8p40_pool40_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0030 : BasePool := (.node gPool8p40_pool40_part_0014
    gPool8p40_pool40_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0031 : BasePool := (.leaf ⟨((-5995, 6640, -4480), (6160,
    245, -7880), (-5120, -7480,
    -4235)), 3, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0032 : BasePool := (.leaf ⟨((-395, -8680, 4960), (-8680,
    -2165, -4480), (4960, -4480,
    -7445)), 3, 0, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0033 : BasePool := (.node gPool8p40_pool40_part_0031
    gPool8p40_pool40_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0034 : BasePool := (.leaf ⟨((3445, -8320, 4360), (-6080,
    -5515, -5720), (7160,
    -680, -6955)), 3, 0, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0035 : BasePool := (.leaf ⟨((-5755, -8180, 260), (-1420,
    685, -9880), (8060, -5720,
    -1555)), 3, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0036 : BasePool := (.node gPool8p40_pool40_part_0034
    gPool8p40_pool40_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0037 : BasePool := (.node gPool8p40_pool40_part_0033
    gPool8p40_pool40_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0038 : BasePool := (.leaf ⟨((-5755, -8180, -260), (-1420,
    685, 9880),
    (-8060, 5720, -1555)), 4, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0039 : BasePool := (.leaf ⟨((-7315, 2020, 6520), (-6820,
    -2555, -6860),
    (280, -9460, 3245)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0040 : BasePool := (.node gPool8p40_pool40_part_0038
    gPool8p40_pool40_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0041 : BasePool := (.leaf ⟨((-5845, 6520, 4840), (-7880,
    -3115,
    -5320), (-1960, -6920, 6955)), 4, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0042 : BasePool := (.leaf ⟨((-8005, -5900, -1100),
    (-1100,
    3245,
    -9400), (5900, -7400, -3245)), 4, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0043 : BasePool := (.node gPool8p40_pool40_part_0041
    gPool8p40_pool40_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0044 : BasePool := (.node gPool8p40_pool40_part_0040
    gPool8p40_pool40_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0045 : BasePool := (.node gPool8p40_pool40_part_0037
    gPool8p40_pool40_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0046 : BasePool := (.leaf ⟨((-5165, 6380,
    5720), (6380, -1595, 7540), (5720, 7540, -3245)), 4, 0, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0047 : BasePool := (.leaf ⟨((2605, -4360, -8620),
    (-1240, -9005, 4180), (-9580, -20, -2885)), 4, 0, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0048 : BasePool := (.node gPool8p40_pool40_part_0046
    gPool8p40_pool40_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0049 : BasePool := (.leaf ⟨((1719, -4710,
    -8658), (9570, -1305, 2610), (-2358, -8730, 4281)), 0, 2, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0050 : BasePool := (.leaf ⟨((-729, -90,
    -9978), (2430, -9705, -90), (-9678, -2430, 729)), 0, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0051 : BasePool := (.node gPool8p40_pool40_part_0049
    gPool8p40_pool40_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0052 : BasePool := (.node gPool8p40_pool40_part_0048
    gPool8p40_pool40_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0053 : BasePool := (.leaf ⟨((-1929, -7830, 5922), (-9810,
    1305, -1470), (378, -6090, -7929)), 0, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0054 : BasePool := (.leaf ⟨((-2313, -5166, -8250), (9450,
    -3225, -630), (-2334, -7938, 5625)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0055 : BasePool := (.node gPool8p40_pool40_part_0053
    gPool8p40_pool40_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0056 : BasePool := (.leaf ⟨((3417, -9306, -1350), (-8910,
    -2745, -3630), (3006, 2442, -9225)), 0, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0057 : BasePool := (.leaf ⟨((1065, -7470, 6570), (-9846,
    153, 1770), (-1422, -6654, -7335)), 0, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0058 : BasePool := (.node gPool8p40_pool40_part_0056
    gPool8p40_pool40_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0059 : BasePool := (.node gPool8p40_pool40_part_0055
    gPool8p40_pool40_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0060 : BasePool := (.node gPool8p40_pool40_part_0052
    gPool8p40_pool40_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0061 : BasePool := (.node gPool8p40_pool40_part_0045
    gPool8p40_pool40_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0062 : BasePool := (.node gPool8p40_pool40_part_0030
    gPool8p40_pool40_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0063 : BasePool := (.leaf ⟨((903, -3654, -9270), (9810,
    -1305, 1470), (-1746,
    -9222, 3465)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0064 : BasePool := (.leaf ⟨((3255, 7074, 6282), (4410,
    4743,
    -7626), (-8370, 5250,
    -1575)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0065 : BasePool := (.node gPool8p40_pool40_part_0063
    gPool8p40_pool40_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0066 : BasePool := (.leaf ⟨((5145, -7506, -4158), (-3510,
    2583, -9006), (7830,
    6090, -1305)), 0, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0067 : BasePool := (.leaf ⟨((855, 4446, -8922), (-3510,
    -8247, -4446), (-9330, 3510,
    855)), 0, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0068 : BasePool := (.node gPool8p40_pool40_part_0066
    gPool8p40_pool40_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0069 : BasePool := (.node gPool8p40_pool40_part_0065
    gPool8p40_pool40_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0070 : BasePool := (.leaf ⟨((3255, -8370, 4410), (8550,
    4599, 2418),
    (-4050, 2982, 8649)), 0, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0071 : BasePool := (.leaf ⟨((-4795, -8780, 140), (-4820,
    2765, 8320),
    (-7340, 3920, -5555)), 3, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0072 : BasePool := (.node gPool8p40_pool40_part_0070
    gPool8p40_pool40_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0073 : BasePool := (.leaf ⟨((-2125, -8000, -5620), (7120,
    2675,
    -6500), (6700, -5380, 5125)), 3, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0074 : BasePool := (.leaf ⟨((4805, -8660, 1420), (6740,
    2605,
    -6920), (5620, 4280, 7085)), 4, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0075 : BasePool := (.node gPool8p40_pool40_part_0073
    gPool8p40_pool40_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0076 : BasePool := (.node gPool8p40_pool40_part_0072
    gPool8p40_pool40_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0077 : BasePool := (.node gPool8p40_pool40_part_0069
    gPool8p40_pool40_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0078 : BasePool := (.leaf ⟨((7641, -2862,
    -5790), (-6138, -6009, -5130), (-2010, 7470, -6345)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0079 : BasePool := (.leaf ⟨((3177, -8814,
    3510), (-6630, 585, 7470), (-6786, -4698, -5655)), 0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0080 : BasePool := (.node gPool8p40_pool40_part_0078
    gPool8p40_pool40_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0081 : BasePool := (.leaf ⟨((-6873,
    6786, 2610), (6570, 7335, -1770), (-3114, 498, -9495)), 0, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0082 : BasePool := (.leaf ⟨((1593, 6174,
    7710), (-9450, 3225, -630), (-2874, -7182, 6345)), 0, 1, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0083 : BasePool := (.node gPool8p40_pool40_part_0081
    gPool8p40_pool40_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0084 : BasePool := (.node gPool8p40_pool40_part_0080
    gPool8p40_pool40_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0085 : BasePool := (.leaf ⟨((6615, -6030, 4470), (7434,
    6087, -2790), (-1038, 5166, 8505)), 0, 1, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0086 : BasePool := (.leaf ⟨((2295, -7830, -5790), (-1278,
    5655, -8154), (9654, 2610, 297)), 0, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0087 : BasePool := (.node gPool8p40_pool40_part_0085
    gPool8p40_pool40_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0088 : BasePool := (.leaf ⟨((-4089, 7830, 4698), (2430,
    5895, -7710), (-8802, -2010, -4311)), 0, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0089 : BasePool := (.leaf ⟨((2871, 6570, 6978), (2610,
    -7545, 6030), (9222, 90, -3879)), 0, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0090 : BasePool := (.node gPool8p40_pool40_part_0088
    gPool8p40_pool40_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0091 : BasePool := (.node gPool8p40_pool40_part_0087
    gPool8p40_pool40_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0092 : BasePool := (.node gPool8p40_pool40_part_0084
    gPool8p40_pool40_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0093 : BasePool := (.node gPool8p40_pool40_part_0077
    gPool8p40_pool40_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0094 : BasePool := (.leaf ⟨((-1305, 8730, 4710), (-9918,
    -1065, -774), (-174, -4770, 8793)),
    0, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0095 : BasePool := (.leaf ⟨((-2199, 6570, 7218), (7470,
    5895, -3090), (-6282, 4710, -6201)), 0, 2,
    21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0096 : BasePool := (.node gPool8p40_pool40_part_0094
    gPool8p40_pool40_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0097 : BasePool := (.leaf ⟨((1719, 4710, 8658), (-9570,
    -1305, 2610), (2358, -8730, 4281)), 0,
    3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0098 : BasePool := (.leaf ⟨((5817, -7506, 3150), (-6570,
    -6615, -3630), (4806, 42, -8775)), 0, 4, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0099 : BasePool := (.node gPool8p40_pool40_part_0097
    gPool8p40_pool40_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0100 : BasePool := (.node gPool8p40_pool40_part_0096
    gPool8p40_pool40_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0101 : BasePool := (.leaf ⟨((2361, -9198, -3150), (-9702,
    -2439, -150), (-630, 3090,
    -9495)), 0, 4, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0102 : BasePool := (.leaf ⟨((4743, 7626, 4410), (-5250,
    -1575, 8370), (7074, -6282,
    3255)), 0, 4, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0103 : BasePool := (.node gPool8p40_pool40_part_0101
    gPool8p40_pool40_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0104 : BasePool := (.leaf ⟨((6777, -6786, -2850), (-7290,
    -5655, -3870), (1014,
    4698, -8775)), 0, 4, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0105 : BasePool := (.leaf ⟨((-2295, -8490, -4770), (9330,
    -3321, 1422), (-2790,
    -4122, 8679)), 0, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0106 : BasePool := (.node gPool8p40_pool40_part_0104
    gPool8p40_pool40_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0107 : BasePool := (.node gPool8p40_pool40_part_0103
    gPool8p40_pool40_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0108 : BasePool := (.node gPool8p40_pool40_part_0100
    gPool8p40_pool40_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0109 : BasePool := (.leaf ⟨((-1065, 9918, 774), (-8730,
    -1305, 4710), (4770, -174, 8793)), 0, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0110 : BasePool := (.leaf ⟨((-5895, -4710, 6570), (-3090,
    -6201,
    -7218), (7470, -6282, 2199)), 0, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0111 : BasePool := (.node gPool8p40_pool40_part_0109
    gPool8p40_pool40_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0112 : BasePool := (.leaf ⟨((5625, -2334, 7938), (-8250,
    -2313, 5166), (630, -9450, -3225)), 0, 5, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0113 : BasePool := (.leaf ⟨((4455, 4374, 7818), (-8910,
    1257,
    4374), (930, -8910, 4455)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0114 : BasePool := (.node gPool8p40_pool40_part_0112
    gPool8p40_pool40_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0115 : BasePool := (.node gPool8p40_pool40_part_0111
    gPool8p40_pool40_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0116 : BasePool := (.leaf ⟨((-6345, -7734, 162), (5790,
    -4887, -6534), (5130, -4050, 7575)), 0, 6, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0117 : BasePool := (.leaf ⟨((-827, 2764, -9580), (-9764,
    1723, 1340), (2020, 9460, 2555)), 2, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0118 : BasePool := (.node gPool8p40_pool40_part_0116
    gPool8p40_pool40_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0119 : BasePool := (.leaf ⟨((7853, -6196, -200), (-1396,
    -1453, -9800), (6040, 7720, -2005)), 2, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0120 : BasePool := (.leaf ⟨((-1421, 8572, -4960), (9860,
    755,
    -1520), (-928, -5104, -8555)), 2, 1, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0121 : BasePool := (.node gPool8p40_pool40_part_0119
    gPool8p40_pool40_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0122 : BasePool := (.node gPool8p40_pool40_part_0118
    gPool8p40_pool40_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0123 : BasePool := (.node gPool8p40_pool40_part_0115
    gPool8p40_pool40_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0124 : BasePool := (.node gPool8p40_pool40_part_0108
    gPool8p40_pool40_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0125 : BasePool := (.node gPool8p40_pool40_part_0093
    gPool8p40_pool40_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0126 : BasePool := (.node gPool8p40_pool40_part_0062
    gPool8p40_pool40_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0127 : BasePool := (.leaf ⟨((-1555, 9020, -4040), (-836,
    3955, 9152), (9848, 1760, 139)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0128 : BasePool := (.leaf ⟨((1427, -6940, -7064), (5020,
    -5645, 6560), (-8536, -4480, 2677)), 2, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0129 : BasePool := (.node gPool8p40_pool40_part_0127
    gPool8p40_pool40_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0130 : BasePool := (.leaf ⟨((365, -6520, -7580), (8984,
    -3115, 3112), (-4388, -6920, 5741)), 2, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0131 : BasePool := (.leaf ⟨((5845, 6520, -4840), (-6296,
    7405, 2372), (5128, 1660, 8429)), 2, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0132 : BasePool := (.node gPool8p40_pool40_part_0130
    gPool8p40_pool40_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0133 : BasePool := (.node gPool8p40_pool40_part_0129
    gPool8p40_pool40_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0134 : BasePool := (.leaf ⟨((9275, 620, 3700), (164,
    -9925,
    1252), (3748, -1100, -9211)), 2, 2, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0135 : BasePool := (.leaf ⟨((-4235, -7880, -4480), (8584,
    -5075, 812), (-2912, -3500, 8909)), 2, 2, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0136 : BasePool := (.node gPool8p40_pool40_part_0134
    gPool8p40_pool40_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0137 : BasePool := (.leaf ⟨((3571, 580, -9328), (-2372,
    9715, -304), (9040, 2320, 3605)), 2, 3, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0138 : BasePool := (.leaf ⟨((7637, 5240, 3784), (1880,
    -7405, 6460), (6184, -4220, -6637)), 2, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0139 : BasePool := (.node gPool8p40_pool40_part_0137
    gPool8p40_pool40_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0140 : BasePool := (.node gPool8p40_pool40_part_0136
    gPool8p40_pool40_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0141 : BasePool := (.node gPool8p40_pool40_part_0133
    gPool8p40_pool40_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0142 : BasePool := (.leaf ⟨((8525, 5120, -1100), (3616,
    -4235, 8312), (3788, -7480, -5459)),
    2, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0143 : BasePool := (.leaf ⟨((5491, 6460, 5312), (6212,
    -7405, 2584), (5600, 1880, -8075)), 2, 3,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0144 : BasePool := (.node gPool8p40_pool40_part_0142
    gPool8p40_pool40_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0145 : BasePool := (.leaf ⟨((-3259, -8380, -4388),
    (-8788,
    965, 4684), (-3500, 5380, -7675)), 2,
    3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0146 : BasePool := (.leaf ⟨((-7301, -6380, 2468), (-6268,
    7685, 1324), (-2740, -580, -9605)), 2, 3,
    21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0147 : BasePool := (.node gPool8p40_pool40_part_0145
    gPool8p40_pool40_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0148 : BasePool := (.node gPool8p40_pool40_part_0144
    gPool8p40_pool40_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0149 : BasePool := (.leaf ⟨((8747, -2296, -4280), (4696,
    1747, 8660), (-1240, -9580,
    2605)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0150 : BasePool := (.leaf ⟨((-4717, 5156, -7160), (-7844,
    1267, 6080), (4040, 8480, 3445)),
    2, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0151 : BasePool := (.node gPool8p40_pool40_part_0149
    gPool8p40_pool40_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0152 : BasePool := (.leaf ⟨((-7283, -6656, -1660), (4256,
    -6283, 6520), (-5380, 4040,
    7405)), 2, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0153 : BasePool := (.leaf ⟨((5365, 7888, -3016), (7280,
    -2509, 6388), (4280, -5620,
    -7085)), 2, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0154 : BasePool := (.node gPool8p40_pool40_part_0152
    gPool8p40_pool40_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0155 : BasePool := (.node gPool8p40_pool40_part_0151
    gPool8p40_pool40_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0156 : BasePool := (.node gPool8p40_pool40_part_0148
    gPool8p40_pool40_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0157 : BasePool := (.node gPool8p40_pool40_part_0141
    gPool8p40_pool40_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0158 : BasePool := (.leaf ⟨((-5485, -7132, -4376), (2020,
    3949, -8968), (8120, -5800, -725)), 2, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0159 : BasePool := (.leaf ⟨((-4045, 8240, -3980), (9040,
    2923,
    -3136), (-1420, -4864, -8627)), 2, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0160 : BasePool := (.node gPool8p40_pool40_part_0158
    gPool8p40_pool40_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0161 : BasePool := (.leaf ⟨((-2995, 4820, -8240), (6700,
    7213, 1784), (6800, -4984, -5387)), 2, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0162 : BasePool := (.leaf ⟨((5845, 1960, 7880), (-8120,
    1363,
    5684), (40, -9716, 2387)), 2, 5, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0163 : BasePool := (.node gPool8p40_pool40_part_0161
    gPool8p40_pool40_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0164 : BasePool := (.node gPool8p40_pool40_part_0160
    gPool8p40_pool40_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0165 : BasePool := (.leaf ⟨((6955, -6920, -1960),
    (-680, -3347, 9404), (-7160, -6404, -2797)), 2, 5, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0166 : BasePool := (.leaf ⟨((-2995, 7412, 6016),
    (9460, 1459, 2912), (1280, 6560, -7445)), 2, 5, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0167 : BasePool := (.node gPool8p40_pool40_part_0165
    gPool8p40_pool40_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0168 : BasePool := (.leaf ⟨((-245, 9040, 4280),
    (-10000, -307, 76), (200, -4276, 9043)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0169 : BasePool := (.leaf ⟨((4595, 8576, 2332), (-8480,
    3445, 4040), (2660, -3832, 8851)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0170 : BasePool := (.node gPool8p40_pool40_part_0168
    gPool8p40_pool40_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0171 : BasePool := (.node gPool8p40_pool40_part_0167
    gPool8p40_pool40_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0172 : BasePool := (.node gPool8p40_pool40_part_0164
    gPool8p40_pool40_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0173 : BasePool := (.leaf ⟨((-8845,
    4304, 1828), (2320, 7435, -6280), (-4060, -5128, -7571)), 2, 6, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0174 : BasePool := (.leaf ⟨((43, -6040,
    -7976), (760, 7955, -6020), (9976, -580, 493)), 3, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0175 : BasePool := (.node gPool8p40_pool40_part_0173
    gPool8p40_pool40_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0176 : BasePool := (.leaf ⟨((-3451, 8260,
    -4468), (8468, 4795, 2324), (4060, -2980, -8645)), 3, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0177 : BasePool := (.leaf ⟨((325, 6380, -7700),
    (-9724, -1595, -1732), (-2332, 7540, 6149)), 3, 2, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0178 : BasePool := (.node gPool8p40_pool40_part_0176
    gPool8p40_pool40_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0179 : BasePool := (.node gPool8p40_pool40_part_0175
    gPool8p40_pool40_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0180 : BasePool := (.leaf ⟨((-2125,
    5620, 8000), (-1676, -8275, 5368), (9632, -200, 2699)), 3, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0181 : BasePool := (.leaf ⟨((-1165, 9820,
    1520), (-8284, -1805, 5312), (5488, -640, 8341)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0182 : BasePool := (.node gPool8p40_pool40_part_0180
    gPool8p40_pool40_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0183 : BasePool := (.leaf ⟨((-7571, 728,
    -6500), (-5720, 4085, 7120), (3172, 9104, -2675)), 3, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0184 : BasePool := (.leaf ⟨((7853, 6196, 200),
    (1396, -1453, -9800), (-6040, 7720, -2005)), 3, 4, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0185 : BasePool := (.node gPool8p40_pool40_part_0183
    gPool8p40_pool40_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0186 : BasePool := (.node gPool8p40_pool40_part_0182
    gPool8p40_pool40_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0187 : BasePool := (.node gPool8p40_pool40_part_0179
    gPool8p40_pool40_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0188 : BasePool := (.node gPool8p40_pool40_part_0172
    gPool8p40_pool40_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0189 : BasePool := (.node gPool8p40_pool40_part_0157
    gPool8p40_pool40_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0190 : BasePool := (.leaf ⟨((-1595, 9860, 580), (5452,
    389,
    8380), (8236, 1652, -5435)), 3, 4, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0191 : BasePool := (.leaf ⟨((-3475, -5468, -7624), (4700,
    -8051, 3632), (-8120, -2320, 5365)), 3, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0192 : BasePool := (.node gPool8p40_pool40_part_0190
    gPool8p40_pool40_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0193 : BasePool := (.leaf ⟨((-7795, 2752, 5636), (-1760,
    -9589, 2248), (6020, 760, 7955)), 3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0194 : BasePool := (.leaf ⟨((-9275, 3332, -1724), (2900,
    3451, -8932), (-2380, -8780, -4165)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0195 : BasePool := (.node gPool8p40_pool40_part_0193
    gPool8p40_pool40_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0196 : BasePool := (.node gPool8p40_pool40_part_0192
    gPool8p40_pool40_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0197 : BasePool := (.leaf ⟨((-5845, 7480, -3160), (4840,
    83,
    -8756), (-6520, -6644, -3667)), 3, 5,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0198 : BasePool := (.leaf ⟨((2995, -9460, -1280), (-3700,
    -2387, 8984), (-8800, -2216, -4213)), 3, 5,
    21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0199 : BasePool := (.node gPool8p40_pool40_part_0197
    gPool8p40_pool40_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0200 : BasePool := (.leaf ⟨((-4525, -7832, -4276), (8600,
    -2549, -4432), (2380, -5680, 7885)),
    3, 5, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0201 : BasePool := (.leaf ⟨((365, 9628, 2696), (-7780,
    -1421, 6128), (6280, -2320, 7435)), 3, 6,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0202 : BasePool := (.node gPool8p40_pool40_part_0200
    gPool8p40_pool40_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0203 : BasePool := (.node gPool8p40_pool40_part_0199
    gPool8p40_pool40_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0204 : BasePool := (.node gPool8p40_pool40_part_0196
    gPool8p40_pool40_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0205 : BasePool := (.leaf ⟨((1165, -3004, 9472), (5180,
    -7955, -3160), (8480,
    5272, 629)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0206 : BasePool := (.leaf ⟨((4165, -4468, 7924), (6820,
    7301, 532), (-6020, 5180,
    6085)), 3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0207 : BasePool := (.node gPool8p40_pool40_part_0205
    gPool8p40_pool40_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0208 : BasePool := (.leaf ⟨((-4045, 9040, -1420), (8240,
    2923, -4864), (-3980,
    -3136, -8627)), 3, 6, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0209 : BasePool := (.leaf ⟨((365, -9692, 2456), (3620,
    2419,
    9008), (-9320, 560,
    3595)), 3, 6, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0210 : BasePool := (.node gPool8p40_pool40_part_0208
    gPool8p40_pool40_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0211 : BasePool := (.node gPool8p40_pool40_part_0207
    gPool8p40_pool40_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0212 : BasePool := (.leaf ⟨((-7955, -3004, 5272), (-5180,
    -1165, -8480),
    (3160, -9472, -629)), 3, 6, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0213 : BasePool := (.leaf ⟨((3445, 7160, 6080), (-9272,
    3629, 980), (-1504,
    -5972, 7885)), 4, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0214 : BasePool := (.node gPool8p40_pool40_part_0212
    gPool8p40_pool40_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0215 : BasePool := (.leaf ⟨((-8203, -5720, 304), (-2600,
    3245, -9100), (5104,
    -7540, -4147)), 4, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0216 : BasePool := (.leaf ⟨((1547, 9880, 304), (-9880,
    1555,
    -260), (-304, -260,
    9997)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0217 : BasePool := (.node gPool8p40_pool40_part_0215
    gPool8p40_pool40_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0218 : BasePool := (.node gPool8p40_pool40_part_0214
    gPool8p40_pool40_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0219 : BasePool := (.node gPool8p40_pool40_part_0211
    gPool8p40_pool40_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0220 : BasePool := (.node gPool8p40_pool40_part_0204
    gPool8p40_pool40_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0221 : BasePool := (.leaf ⟨((-4085, 5720, -7120), (-8536,
    -5165, 748), (-3248, 6380, 6989)), 4, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0222 : BasePool := (.leaf ⟨((3643, 8060, 4676), (-6700,
    5755,
    -4700), (-6476, -1420, 7493)), 4, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0223 : BasePool := (.node gPool8p40_pool40_part_0221
    gPool8p40_pool40_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0224 : BasePool := (.leaf ⟨((-7955, -3160, 5180), (-5272,
    -629, -8480), (3004, -9472, -1165)), 4, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0225 : BasePool := (.leaf ⟨((-5491, 7888, -2780), (-3920,
    -5365, -7480), (-7388, -3016, 6035)), 4, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0226 : BasePool := (.node gPool8p40_pool40_part_0224
    gPool8p40_pool40_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0227 : BasePool := (.node gPool8p40_pool40_part_0223
    gPool8p40_pool40_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0228 : BasePool := (.leaf ⟨((5381, 8092,
    2380), (2380, -4165, 8780), (8092, -4156, -4165)), 4, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0229 : BasePool := (.leaf ⟨((6085, 6020, 5180),
    (-1708, -5381, 8260), (7756, -5908, -2245)), 4, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0230 : BasePool := (.node gPool8p40_pool40_part_0228
    gPool8p40_pool40_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0231 : BasePool := (.leaf ⟨((4915, -8620,
    1280), (428, -1229, -9920), (8704, 4928, -235)), 4, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0232 : BasePool := (.leaf ⟨((4795, -8260, -2980),
    (8468, 3451, 4060), (-2324, -4468, 8645)), 4, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0233 : BasePool := (.node gPool8p40_pool40_part_0231
    gPool8p40_pool40_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0234 : BasePool := (.node gPool8p40_pool40_part_0230
    gPool8p40_pool40_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0235 : BasePool := (.node gPool8p40_pool40_part_0227
    gPool8p40_pool40_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0236 : BasePool := (.leaf ⟨((3835, -8980, 2180), (7748,
    4411, 4540), (-5036, -52, 8645)), 4, 4, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0237 : BasePool := (.leaf ⟨((-8555, -4960, 1520), (928,
    1421, 9860), (-5104, 8572, -755)), 4, 4, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0238 : BasePool := (.node gPool8p40_pool40_part_0236
    gPool8p40_pool40_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0239 : BasePool := (.leaf ⟨((3221, 4672, -8240), (8320,
    2765, 4820), (4528, -8404, -2995)), 4, 4, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0240 : BasePool := (.leaf ⟨((5165, -3476, -7832), (4180,
    9005, -1240), (7480, -2632, 6101)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0241 : BasePool := (.node gPool8p40_pool40_part_0239
    gPool8p40_pool40_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0242 : BasePool := (.node gPool8p40_pool40_part_0238
    gPool8p40_pool40_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0243 : BasePool := (.leaf ⟨((5555, -3920, -7340), (4880,
    8683, -944), (6740, -3056, 6733)), 4, 6, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0244 : BasePool := (.leaf ⟨((5075, 2900, -8120), (8620,
    -1925, 4700), (-200, -9380, -3475)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0245 : BasePool := (.node gPool8p40_pool40_part_0243
    gPool8p40_pool40_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0246 : BasePool := (.leaf ⟨((5817, 7506, -3150), (6570,
    -6615, -3630), (-4806, 42, -8775)), 0, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0247 : BasePool := (.leaf ⟨((-729, 2430, 9678), (-90,
    -9705,
    2430), (9978, 90, 729)), 0, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0248 : BasePool := (.node gPool8p40_pool40_part_0246
    gPool8p40_pool40_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0249 : BasePool := (.node gPool8p40_pool40_part_0245
    gPool8p40_pool40_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0250 : BasePool := (.node gPool8p40_pool40_part_0242
    gPool8p40_pool40_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0251 : BasePool := (.node gPool8p40_pool40_part_0235
    gPool8p40_pool40_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0252 : BasePool := (.node gPool8p40_pool40_part_0220
    gPool8p40_pool40_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0253 : BasePool := (.node gPool8p40_pool40_part_0189
    gPool8p40_pool40_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0254 : BasePool := (.node gPool8p40_pool40_part_0126
    gPool8p40_pool40_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0255 : BasePool := (.leaf ⟨((7545, 90, -6570), (6030,
    3879,
    6978),
    (2610, -9222, 2871)), 0, 6, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0256 : BasePool := (.leaf ⟨((629, 5800, -8128), (-7528,
    -5075, -4204),
    (-6560, 6380, 4045)), 3, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0257 : BasePool := (.node gPool8p40_pool40_part_0255
    gPool8p40_pool40_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0258 : BasePool := (.leaf ⟨((8005, -5380, -2660), (-5900,
    -7867,
    -1844), (-1100, 3044, -9467)), 3, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0259 : BasePool := (.leaf ⟨((4805, -452, -8764), (-8660,
    -1861,
    -4652), (-1420, 9820, -1285)), 3, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0260 : BasePool := (.node gPool8p40_pool40_part_0258
    gPool8p40_pool40_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0261 : BasePool := (.node gPool8p40_pool40_part_0257
    gPool8p40_pool40_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0262 : BasePool := (.leaf ⟨((-5365, -8336, -1352),
    (-2320, 2995, -9260), (8120, -4652, -3539)), 4, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0263 : BasePool := (.leaf ⟨((-2185, -6670, -7130),
    (7682, 3335, -5474), (6026, -6670, 4393)), 2, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0264 : BasePool := (.node gPool8p40_pool40_part_0262
    gPool8p40_pool40_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0265 : BasePool := (.leaf ⟨((-4089, 7830, 4698),
    (8910, 2295, 3930), (1998, 5790, -7911)), 0, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0266 : BasePool := (.leaf ⟨((-3335, 9338, -1334), (9430,
    3335, -230), (230, -1334, -9913)), 3, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0267 : BasePool := (.node gPool8p40_pool40_part_0265
    gPool8p40_pool40_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0268 : BasePool := (.node gPool8p40_pool40_part_0264
    gPool8p40_pool40_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0269 : BasePool := (.node gPool8p40_pool40_part_0261
    gPool8p40_pool40_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0270 : BasePool := (.leaf ⟨((7685, -580,
    -6380), (5020, -5645, 6560), (-3980, -8240, -4045)), 2, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0271 : BasePool := (.leaf ⟨((3303, 7710,
    5454), (6954, -5895, 4122), (6390, 2430, -7305)), 0, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0272 : BasePool := (.node gPool8p40_pool40_part_0270
    gPool8p40_pool40_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0273 : BasePool := (.leaf ⟨((-3609,
    9162, -1770), (162, 1959, 9810), (9330, 3510, -855)), 0, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0274 : BasePool := (.leaf ⟨((1305, 9810,
    1470), (7830, -1929, 5922), (6090, 378, -7929)), 0, 6, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0275 : BasePool := (.node gPool8p40_pool40_part_0273
    gPool8p40_pool40_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0276 : BasePool := (.node gPool8p40_pool40_part_0272
    gPool8p40_pool40_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0277 : BasePool := (.leaf ⟨((5771, 4928, 6520), (4640,
    4595,
    -7580), (-6728, 7396, 365)), 2, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0278 : BasePool := (.leaf ⟨((-6349, -5932, 4960), (7340,
    -2605, 6280), (-2432, 7624, 6005)), 2, 1, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0279 : BasePool := (.node gPool8p40_pool40_part_0277
    gPool8p40_pool40_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0280 : BasePool := (.leaf ⟨((-5683, 5900, -5744), (8180,
    3245, -4760), (-944, -7400, -6667)), 2, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0281 : BasePool := (.leaf ⟨((-2555, -6860, -6820),
    (-4060,
    7163, -5684), (8780, 1316, -4613)), 2, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0282 : BasePool := (.node gPool8p40_pool40_part_0280
    gPool8p40_pool40_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0283 : BasePool := (.node gPool8p40_pool40_part_0279
    gPool8p40_pool40_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0284 : BasePool := (.node gPool8p40_pool40_part_0276
    gPool8p40_pool40_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0285 : BasePool := (.node gPool8p40_pool40_part_0269
    gPool8p40_pool40_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0286 : BasePool := (.leaf ⟨((-2605, 9512, 1684), (-1240,
    -2059, 9712), (9580, 2320,
    1715)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0287 : BasePool := (.leaf ⟨((4805, -2020, -8540), (-1420,
    -9787, 1516), (-8660, 484,
    -4987)), 2, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0288 : BasePool := (.node gPool8p40_pool40_part_0286
    gPool8p40_pool40_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0289 : BasePool := (.leaf ⟨((3245, -8008, 5044), (8840,
    4469, 1408), (-3380, 4000,
    8525)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0290 : BasePool := (.leaf ⟨((8555, 2320, 4640), (3056,
    -9485, -892), (4192, 2180, -8819)),
    3, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0291 : BasePool := (.node gPool8p40_pool40_part_0289
    gPool8p40_pool40_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0292 : BasePool := (.node gPool8p40_pool40_part_0288
    gPool8p40_pool40_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0293 : BasePool := (.leaf ⟨((7213, -4984, -4820), (1784,
    -5387, 8240), (-6700,
    -6800, -2995)), 3, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0294 : BasePool := (.leaf ⟨((-3335, -1334, 9338), (-9430,
    713, -3266), (-230,
    -9890, -1495)), 2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0295 : BasePool := (.node gPool8p40_pool40_part_0293
    gPool8p40_pool40_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0296 : BasePool := (.leaf ⟨((-595, 9160, 3980), (-4760,
    3245, -8180),
    (-8780, -2380, 4165)), 3, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0297 : BasePool := (.leaf ⟨((-4595, -8260, 3280), (-2660,
    -2245, -9380),
    (8480, -5180, -1165)), 3, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0298 : BasePool := (.node gPool8p40_pool40_part_0296
    gPool8p40_pool40_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0299 : BasePool := (.node gPool8p40_pool40_part_0295
    gPool8p40_pool40_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0300 : BasePool := (.node gPool8p40_pool40_part_0292
    gPool8p40_pool40_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0301 : BasePool := (.leaf ⟨((2605, 8660, -4280),
    (6740, -4805, -5620), (-6920, -1420, -7085)), 3, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0302 : BasePool := (.leaf ⟨((-3609, 1890, 9138),
    (-8550, 3255, -4050), (-3738, -9270, 441)), 0, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0303 : BasePool := (.node gPool8p40_pool40_part_0301
    gPool8p40_pool40_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0304 : BasePool := (.leaf ⟨((755, -9860,
    1520), (1060, 1595, 9820), (-9920, -580, 1165)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0305 : BasePool := (.leaf ⟨((-4795, -4820, 7340),
    (-8780, 2765, -3920), (-140, -8320, -5555)), 3, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0306 : BasePool := (.node gPool8p40_pool40_part_0304
    gPool8p40_pool40_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0307 : BasePool := (.node gPool8p40_pool40_part_0303
    gPool8p40_pool40_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0308 : BasePool := (.leaf ⟨((-2583,
    3510, -9006), (7506, -5145, -4158), (-6090, -7830, -1305)), 0, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0309 : BasePool := (.leaf ⟨((2871, 9570,
    522), (4470, -855, -8910), (-8478, 2790, -4521)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0310 : BasePool := (.node gPool8p40_pool40_part_0308
    gPool8p40_pool40_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0311 : BasePool := (.leaf ⟨((6777, 7290,
    1014), (6786, -5655, -4698), (-2850, 3870, -8775)), 0, 3, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0312 : BasePool := (.leaf ⟨((9705, -1890,
    -1530), (-1386, 873, -9870), (1998, 9786, 585)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0313 : BasePool := (.node gPool8p40_pool40_part_0311
    gPool8p40_pool40_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0314 : BasePool := (.node gPool8p40_pool40_part_0310
    gPool8p40_pool40_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0315 : BasePool := (.node gPool8p40_pool40_part_0307
    gPool8p40_pool40_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0316 : BasePool := (.node gPool8p40_pool40_part_0300
    gPool8p40_pool40_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0317 : BasePool := (.node gPool8p40_pool40_part_0285
    gPool8p40_pool40_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0318 : BasePool := (.leaf ⟨((-7575, -4050, -5130),
    (-6534,
    4887, 5790), (162, 7734, -6345)), 0, 4,
    20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0319 : BasePool := (.leaf ⟨((5145, 7506, 4158), (3510,
    2583,
    -9006), (-7830, 6090, -1305)), 0, 5, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0320 : BasePool := (.node gPool8p40_pool40_part_0318
    gPool8p40_pool40_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0321 : BasePool := (.leaf ⟨((-4455, 6846, 5778), (6090,
    7047, -3654), (-6570, 1890, -7305)), 0, 5,
    12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0322 : BasePool := (.leaf ⟨((-5655, -2610, -7830),
    (-7290,
    -2871, 6222), (-3870, 9222, -279)), 0, 5, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0323 : BasePool := (.node gPool8p40_pool40_part_0321
    gPool8p40_pool40_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0324 : BasePool := (.node gPool8p40_pool40_part_0320
    gPool8p40_pool40_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0325 : BasePool := (.leaf ⟨((-3465, -4386, 8298), (6330,
    -7623, -1386), (6930, 4770, 5415)),
    0, 6, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0326 : BasePool := (.leaf ⟨((5741, -6712, -4700), (-5800,
    725, -8120), (5788, 7384, -3475)), 2, 1,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0327 : BasePool := (.node gPool8p40_pool40_part_0325
    gPool8p40_pool40_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0328 : BasePool := (.leaf ⟨((3725, 4880, 7900), (4304,
    6635,
    -6128), (-8228, 5680, 371)), 2, 2,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0329 : BasePool := (.leaf ⟨((2821, 9460, 1628), (7172,
    -3205, 6196), (6380, -580, -7685)), 2, 2, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0330 : BasePool := (.node gPool8p40_pool40_part_0328
    gPool8p40_pool40_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0331 : BasePool := (.node gPool8p40_pool40_part_0327
    gPool8p40_pool40_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0332 : BasePool := (.node gPool8p40_pool40_part_0324
    gPool8p40_pool40_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0333 : BasePool := (.leaf ⟨((-7379, -6728, 620), (-4280,
    5365, 7280), (-5228, 5104,
    -6835)), 2, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0334 : BasePool := (.leaf ⟨((-4205, -2660, -8680),
    (-8932,
    -499, 4480), (-1624, 9632,
    -2165)), 2, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0335 : BasePool := (.node gPool8p40_pool40_part_0333
    gPool8p40_pool40_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0336 : BasePool := (.leaf ⟨((-5365, 3920, 7480), (-7888,
    -5491, -2780), (3016,
    -7388, 6035)), 2, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0337 : BasePool := (.leaf ⟨((1235, -9064, -4052), (9880,
    1525, -400), (980, -3952,
    9139)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0338 : BasePool := (.node gPool8p40_pool40_part_0336
    gPool8p40_pool40_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0339 : BasePool := (.node gPool8p40_pool40_part_0335
    gPool8p40_pool40_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0340 : BasePool := (.leaf ⟨((-7795, -2752, -5636), (1760,
    -9589, 2248),
    (-6020, 760, 7955)), 2, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0341 : BasePool := (.leaf ⟨((-1595, 9820, -1060), (-7540,
    -517, 6556), (6380,
    1844, 7483)), 2, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0342 : BasePool := (.node gPool8p40_pool40_part_0340
    gPool8p40_pool40_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0343 : BasePool := (.leaf ⟨((-1421, -8572, 4960), (-9860,
    755, -1520), (928,
    -5104, -8555)), 3, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0344 : BasePool := (.leaf ⟨((1235, 9064, 4052), (-9880,
    1525, -400), (-980, -3952,
    9139)), 3, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0345 : BasePool := (.node gPool8p40_pool40_part_0343
    gPool8p40_pool40_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0346 : BasePool := (.node gPool8p40_pool40_part_0342
    gPool8p40_pool40_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0347 : BasePool := (.node gPool8p40_pool40_part_0339
    gPool8p40_pool40_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0348 : BasePool := (.node gPool8p40_pool40_part_0332
    gPool8p40_pool40_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0349 : BasePool := (.leaf ⟨((-7405, -6728, -4), (-5240,
    5771, -6272), (4220, -4640, -7795)), 3, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0350 : BasePool := (.leaf ⟨((-3245, -5452, -7736),
    (-6860,
    6989, -2048), (6520, 4640, -6005)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0351 : BasePool := (.node gPool8p40_pool40_part_0349
    gPool8p40_pool40_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0352 : BasePool := (.leaf ⟨((-5755, 7300, -3700),
    (-8180, -4987, 2884), (260, 4684, 8837)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0353 : BasePool := (.leaf ⟨((4805, 2020, 8540), (1420,
    -9787, 1516), (8660, 484, -4987)), 3, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0354 : BasePool := (.node gPool8p40_pool40_part_0352
    gPool8p40_pool40_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0355 : BasePool := (.node gPool8p40_pool40_part_0351
    gPool8p40_pool40_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0356 : BasePool := (.leaf ⟨((2005, 9800, -200),
    (-7960, 1747, 5804), (5720, -1004, 8147)), 3, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0357 : BasePool := (.leaf ⟨((-8845, -4304, -1828),
    (-2320, 7435, -6280), (4060, -5128, -7571)), 3, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0358 : BasePool := (.node gPool8p40_pool40_part_0356
    gPool8p40_pool40_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0359 : BasePool := (.leaf ⟨((2245, -7756,
    5908), (5180, 6085, 6020), (-8260, 1708, 5381)), 3, 6, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0360 : BasePool := (.leaf ⟨((-1305, 6090, -7830),
    (9570, -1305, -2610), (-2610, -7830, -5655)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0361 : BasePool := (.node gPool8p40_pool40_part_0359
    gPool8p40_pool40_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0362 : BasePool := (.node gPool8p40_pool40_part_0358
    gPool8p40_pool40_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0363 : BasePool := (.node gPool8p40_pool40_part_0355
    gPool8p40_pool40_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0364 : BasePool := (.leaf ⟨((-713, -9430, -3266), (-1334,
    3335, -9338), (9890, -230, -1495)), 3, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0365 : BasePool := (.leaf ⟨((-1235, -980, -9880), (-4820,
    -8645, 1460), (-8680, 4940, 595)), 2, 0, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0366 : BasePool := (.node gPool8p40_pool40_part_0364
    gPool8p40_pool40_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0367 : BasePool := (.leaf ⟨((5075, -8600, 620), (8120,
    4525,
    -3700), (2900, 2380, 9275)), 3, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0368 : BasePool := (.leaf ⟨((1065, 7470, -6570), (9846,
    153,
    1770), (1422, -6654, -7335)), 0, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0369 : BasePool := (.node gPool8p40_pool40_part_0367
    gPool8p40_pool40_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0370 : BasePool := (.node gPool8p40_pool40_part_0366
    gPool8p40_pool40_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0371 : BasePool := (.leaf ⟨((-7143, -6930, 1026), (-6426,
    7065, 2982), (-2790, 1470, -9495)), 0, 2, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0372 : BasePool := (.leaf ⟨((-9355, -3520, -440), (-2464,
    5555, 7948), (-2552, 7540, -6061)), 2, 2, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0373 : BasePool := (.node gPool8p40_pool40_part_0371
    gPool8p40_pool40_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0374 : BasePool := (.leaf ⟨((-3115, -3880, 8680), (8584,
    -5075, 812), (4088, 7700, 4909)), 2, 2, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0375 : BasePool := (.leaf ⟨((5125, -8380, 1900), (7444,
    5435, 3892), (-4292, -580, 9019)), 3, 2, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0376 : BasePool := (.node gPool8p40_pool40_part_0374
    gPool8p40_pool40_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0377 : BasePool := (.node gPool8p40_pool40_part_0373
    gPool8p40_pool40_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0378 : BasePool := (.node gPool8p40_pool40_part_0370
    gPool8p40_pool40_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0379 : BasePool := (.node gPool8p40_pool40_part_0363
    gPool8p40_pool40_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0380 : BasePool := (.node gPool8p40_pool40_part_0348
    gPool8p40_pool40_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0381 : BasePool := (.node gPool8p40_pool40_part_0317
    gPool8p40_pool40_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0382 : BasePool := (.leaf ⟨((5675, -8120, 1400), (-5656,
    -5075, -6508), (5992, 2900, -7469)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0383 : BasePool := (.leaf ⟨((-4909, -4088, 7700), (-8680,
    3115, -3880), (-812, -8584, -5075)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0384 : BasePool := (.node gPool8p40_pool40_part_0382
    gPool8p40_pool40_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0385 : BasePool := (.leaf ⟨((2185, -2530, 9430),
    (-9614, 1127, 2530), (-1702, -9614, -2185)), 3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0386 : BasePool := (.leaf ⟨((-8441, -2990, -4462),
    (-2530, 9545, -1610), (4738, -230, -8809)), 2, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0387 : BasePool := (.node gPool8p40_pool40_part_0385
    gPool8p40_pool40_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0388 : BasePool := (.node gPool8p40_pool40_part_0384
    gPool8p40_pool40_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0389 : BasePool := (.leaf ⟨((7675,
    -3620, 5300), (-3100, -9325, -1880), (5620, -200, -8275)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0390 : BasePool := (.leaf ⟨((2765,
    -4820, -8320), (-8780, -4795, -140), (-3920, 7340, -5555)), 3, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0391 : BasePool := (.node gPool8p40_pool40_part_0389
    gPool8p40_pool40_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0392 : BasePool := (.leaf ⟨((1305, -2610, -9570), (1470,
    -9495, 2790), (-9810, -1770, -855)), 0, 0, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0393 : BasePool := (.leaf ⟨((-1675, -5600, 8120), (-1120,
    -8075, -5800), (9800, -1880, 725)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0394 : BasePool := (.node gPool8p40_pool40_part_0392
    gPool8p40_pool40_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0395 : BasePool := (.node gPool8p40_pool40_part_0391
    gPool8p40_pool40_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0396 : BasePool := (.node gPool8p40_pool40_part_0388
    gPool8p40_pool40_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0397 : BasePool := (.leaf ⟨((9395, 2080, -2740), (2320,
    -9715, 580), (-2540, -1180, -9605)), 3, 0,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0398 : BasePool := (.leaf ⟨((-4595, 2660, -8480), (8260,
    -2245, -5180), (-3280, -9380, -1165)), 3, 0, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0399 : BasePool := (.node gPool8p40_pool40_part_0397
    gPool8p40_pool40_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0400 : BasePool := (.leaf ⟨((2285, 8680, -4420), (-8120,
    4205, 4060), (5380, 2660, 8005)), 3, 0, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0401 : BasePool := (.leaf ⟨((-1235, 980, 9880), (4820,
    -8645, 1460), (8680, 4940, 595)), 3, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0402 : BasePool := (.node gPool8p40_pool40_part_0400
    gPool8p40_pool40_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0403 : BasePool := (.node gPool8p40_pool40_part_0399
    gPool8p40_pool40_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0404 : BasePool := (.leaf ⟨((4205, -8120, 4060), (8680,
    2285, -4420), (2660, 5380, 8005)), 4, 0, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0405 : BasePool := (.leaf ⟨((-7065, -1470, -6930), (5334,
    5337, -6570), (4662, -8334, -2985)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0406 : BasePool := (.node gPool8p40_pool40_part_0404
    gPool8p40_pool40_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0407 : BasePool := (.leaf ⟨((-4089, 1998, 8910), (-4698,
    7911, -3930), (-7830, -5790, -2295)), 0, 1, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0408 : BasePool := (.leaf ⟨((-1959, -162, -9810), (-9162,
    3609, 1770), (3510, 9330, -855)), 0, 1, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0409 : BasePool := (.node gPool8p40_pool40_part_0407
    gPool8p40_pool40_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0410 : BasePool := (.node gPool8p40_pool40_part_0406
    gPool8p40_pool40_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0411 : BasePool := (.node gPool8p40_pool40_part_0403
    gPool8p40_pool40_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0412 : BasePool := (.node gPool8p40_pool40_part_0396
    gPool8p40_pool40_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0413 : BasePool := (.leaf ⟨((-8649, 4410, -2418), (4050,
    3255, -8550),
    (-2982, -8370, -4599)), 0, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0414 : BasePool := (.leaf ⟨((855, -4470, 8910), (5358,
    -7335, -4194),
    (8406, 5130, 1767)), 0, 3, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0415 : BasePool := (.node gPool8p40_pool40_part_0413
    gPool8p40_pool40_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0416 : BasePool := (.leaf ⟨((6615, 3630, -6570), (42,
    -8775,
    -4806),
    (-7506, 3150, -5817)), 0, 3, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0417 : BasePool := (.leaf ⟨((1305, 9810, -1470), (-3654,
    -903, -9270),
    (-9222, 1746, 3465)), 0, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0418 : BasePool := (.node gPool8p40_pool40_part_0416
    gPool8p40_pool40_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0419 : BasePool := (.node gPool8p40_pool40_part_0415
    gPool8p40_pool40_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0420 : BasePool := (.leaf ⟨((7335, 4470, 5130), (-2526,
    8793,
    -4050), (-6318, 1674, 7575)), 0, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0421 : BasePool := (.leaf ⟨((9657, -1926, 1770), (2610,
    7545,
    -6030), (-174, 6282, 7785)), 0, 4, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0422 : BasePool := (.node gPool8p40_pool40_part_0420
    gPool8p40_pool40_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0423 : BasePool := (.leaf ⟨((2285, -8680, 4420), (8120,
    4205,
    4060), (-5380, 2660, 8005)), 2, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0424 : BasePool := (.leaf ⟨((2995, -9460, -1280), (-9260,
    -3205,
    2020), (-2320, 580, -9715)), 3, 0, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0425 : BasePool := (.node gPool8p40_pool40_part_0423
    gPool8p40_pool40_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0426 : BasePool := (.node gPool8p40_pool40_part_0422
    gPool8p40_pool40_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0427 : BasePool := (.node gPool8p40_pool40_part_0419
    gPool8p40_pool40_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0428 : BasePool := (.leaf ⟨((685, -1420,
    9880), (-8180, -5755, -260), (5720, -8060, -1555)), 3, 0, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0429 : BasePool := (.leaf ⟨((-2885, 20,
    -9580), (-4180, -9005, 1240), (-8620, 4360, 2605)), 4, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0430 : BasePool := (.node gPool8p40_pool40_part_0428
    gPool8p40_pool40_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0431 : BasePool := (.leaf ⟨((4205,
    -2660, 8680), (-4060, 8005, 4420), (-8120, -5380, 2285)), 4, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0432 : BasePool := (.leaf ⟨((3725, -4880,
    7900), (4000, 8525, 3380), (-8380, 1900, 5125)), 4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0433 : BasePool := (.node gPool8p40_pool40_part_0431
    gPool8p40_pool40_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0434 : BasePool := (.node gPool8p40_pool40_part_0430
    gPool8p40_pool40_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0435 : BasePool := (.leaf ⟨((2245,
    -9100, 3500), (9100, 3245, 2600), (-3500, 2600, 9005)), 4, 0, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0436 : BasePool := (.leaf ⟨((3245, 9400,
    -1100), (7400, -3245, -5900), (-5900, 1100, -8005)), 4, 0, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0437 : BasePool := (.node gPool8p40_pool40_part_0435
    gPool8p40_pool40_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0438 : BasePool := (.leaf ⟨((-2245,
    8260, -5180), (2660, -4595, -8480), (-9380, -3280, -1165)), 4, 0, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0439 : BasePool := (.leaf ⟨((-3465,
    -1470, -9270), (-906, -9783, 1890), (-9342, 1494, 3255)), 0, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0440 : BasePool := (.node gPool8p40_pool40_part_0438
    gPool8p40_pool40_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0441 : BasePool := (.node gPool8p40_pool40_part_0437
    gPool8p40_pool40_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0442 : BasePool := (.node gPool8p40_pool40_part_0434
    gPool8p40_pool40_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0443 : BasePool := (.node gPool8p40_pool40_part_0427
    gPool8p40_pool40_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0444 : BasePool := (.node gPool8p40_pool40_part_0412
    gPool8p40_pool40_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0445 : BasePool := (.leaf ⟨((5625, -4950, 6630), (-5454,
    -8247, -1530), (6222, -2754,
    -7335)), 0, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0446 : BasePool := (.leaf ⟨((3417, 3006, -8910), (1350,
    9225, 3630), (9306, -2442,
    2745)), 0, 1, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0447 : BasePool := (.node gPool8p40_pool40_part_0445
    gPool8p40_pool40_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0448 : BasePool := (.leaf ⟨((-297, -2610, 9654), (-8154,
    5655, 1278), (-5790,
    -7830, -2295)), 0, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0449 : BasePool := (.leaf ⟨((1305, -7830, 6090), (-9198,
    -3255, -2214), (3714,
    -5310, -7623)), 0, 2, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0450 : BasePool := (.node gPool8p40_pool40_part_0448
    gPool8p40_pool40_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0451 : BasePool := (.node gPool8p40_pool40_part_0447
    gPool8p40_pool40_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0452 : BasePool := (.leaf ⟨((7047, 1890, -6846), (-3654,
    -7305,
    -5778), (-6090, 6570, -4455)), 0, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0453 : BasePool := (.leaf ⟨((-5625, 630, 8250), (-7938,
    -3225,
    -5166), (2334, -9450, 2313)), 0, 3, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0454 : BasePool := (.node gPool8p40_pool40_part_0452
    gPool8p40_pool40_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0455 : BasePool := (.leaf ⟨((-3465, 1470, 9270), (906,
    -9783, 1890), (9342, 1494, 3255)), 0, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0456 : BasePool := (.leaf ⟨((-7065, 1470, 6930), (-5334,
    5337,
    -6570), (-4662, -8334, -2985)), 0, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0457 : BasePool := (.node gPool8p40_pool40_part_0455
    gPool8p40_pool40_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0458 : BasePool := (.node gPool8p40_pool40_part_0454
    gPool8p40_pool40_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0459 : BasePool := (.node gPool8p40_pool40_part_0451
    gPool8p40_pool40_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0460 : BasePool := (.leaf ⟨((1929, 378,
    -9810), (-5922, -7929, -1470), (-7830, 6090, -1305)), 0, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0461 : BasePool := (.leaf ⟨((3177, -9486,
    150), (-8730, -2985, -3870), (3714, 1098, -9225)), 0, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0462 : BasePool := (.node gPool8p40_pool40_part_0460
    gPool8p40_pool40_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0463 : BasePool := (.leaf ⟨((5655,
    -7290, 3870), (-6786, -6777, -2850), (4698, -1014, -8775)), 0, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0464 : BasePool := (.leaf ⟨((-1959,
    162, 9810), (9162, 3609, 1770), (-3510, 9330, -855)), 0, 4, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0465 : BasePool := (.node gPool8p40_pool40_part_0463
    gPool8p40_pool40_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0466 : BasePool := (.node gPool8p40_pool40_part_0462
    gPool8p40_pool40_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0467 : BasePool := (.leaf ⟨((1305, 9006, -4158), (-6090,
    -2583, -7506), (-7830, 3510, 5145)), 0, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0468 : BasePool := (.leaf ⟨((1305, 1470, -9810), (-6090,
    7929, 378), (7830, 5922, 1929)), 0, 6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0469 : BasePool := (.node gPool8p40_pool40_part_0467
    gPool8p40_pool40_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0470 : BasePool := (.leaf ⟨((-7301, -2468, 6380), (-2740,
    9605, 580), (-6268, -1324, -7685)), 2, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0471 : BasePool := (.leaf ⟨((2555, 1340, 9580), (4588,
    -8891, 20), (8516, 4388, -2885)), 2, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0472 : BasePool := (.node gPool8p40_pool40_part_0470
    gPool8p40_pool40_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0473 : BasePool := (.node gPool8p40_pool40_part_0469
    gPool8p40_pool40_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0474 : BasePool := (.node gPool8p40_pool40_part_0466
    gPool8p40_pool40_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0475 : BasePool := (.node gPool8p40_pool40_part_0459
    gPool8p40_pool40_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0476 : BasePool := (.leaf ⟨((-685, -9880, 1420), (-3112,
    -1141, -9440), (9484, -1088, -2995)), 2,
    1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0477 : BasePool := (.leaf ⟨((-187, 9884, 1540), (-9716,
    187,
    -2380), (-2380, -1540, 9595)), 2, 1, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0478 : BasePool := (.node gPool8p40_pool40_part_0476
    gPool8p40_pool40_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0479 : BasePool := (.leaf ⟨((-8627, 4864, -1420), (-3136,
    -2923, 9040), (3980, 8240, 4045)), 2, 1,
    6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0480 : BasePool := (.leaf ⟨((4915, -4880, 7220), (-6128,
    -7829, -1120), (6196, -3872, -6835)), 2, 1, 21,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0481 : BasePool := (.node gPool8p40_pool40_part_0479
    gPool8p40_pool40_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0482 : BasePool := (.node gPool8p40_pool40_part_0478
    gPool8p40_pool40_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0483 : BasePool := (.leaf ⟨((2827, 1936, -9400), (2864,
    -9523, -1100), (-9160, -2380,
    -3245)), 2, 1, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0484 : BasePool := (.leaf ⟨((-4885, -2080, -8480), (3424,
    -9395, 332), (-8032, -2740,
    5299)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0485 : BasePool := (.node gPool8p40_pool40_part_0483
    gPool8p40_pool40_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0486 : BasePool := (.leaf ⟨((-2797, 200, 9604), (440,
    9995,
    -80), (-9596, 400,
    -2803)), 2, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0487 : BasePool := (.leaf ⟨((-3835, 620, 9220), (3644,
    9275,
    892), (-8492, 3700, -3781)),
    2, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0488 : BasePool := (.node gPool8p40_pool40_part_0486
    gPool8p40_pool40_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0489 : BasePool := (.node gPool8p40_pool40_part_0485
    gPool8p40_pool40_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0490 : BasePool := (.node gPool8p40_pool40_part_0482
    gPool8p40_pool40_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0491 : BasePool := (.leaf ⟨((2605, 8620, -4360), (-4756,
    5075, 7192),
    (8408, 200, 5419)), 2, 2, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0492 : BasePool := (.leaf ⟨((-5381, 8260, -1708), (-5908,
    -2245, 7756), (6020,
    5180, 6085)), 2, 2, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0493 : BasePool := (.node gPool8p40_pool40_part_0491
    gPool8p40_pool40_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0494 : BasePool := (.leaf ⟨((-5459, -1100, 8312), (-3788,
    -8525, -3616),
    (7480, -5120, 4235)), 2, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0495 : BasePool := (.leaf ⟨((4795, 2980, -8260), (-2324,
    -8645, -4468),
    (-8468, 4060, -3451)), 2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0496 : BasePool := (.node gPool8p40_pool40_part_0494
    gPool8p40_pool40_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0497 : BasePool := (.node gPool8p40_pool40_part_0493
    gPool8p40_pool40_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0498 : BasePool := (.leaf ⟨((-2797, 9596, -440), (9604,
    2803, 80), (200, -400, -9995)), 2, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0499 : BasePool := (.leaf ⟨((5755, -2540, -7780), (-1508,
    9019,
    -4060), (8044, 3508, 4805)), 2, 4, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0500 : BasePool := (.node gPool8p40_pool40_part_0498
    gPool8p40_pool40_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0501 : BasePool := (.leaf ⟨((4595, 7580, -4640), (-2660,
    6157, 7424), (8480, -2176, 4843)), 2, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0502 : BasePool := (.leaf ⟨((-3629, 9128, 1900), (-7720,
    -4085,
    4880), (5228, 304, 8525)), 3, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0503 : BasePool := (.node gPool8p40_pool40_part_0501
    gPool8p40_pool40_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0504 : BasePool := (.node gPool8p40_pool40_part_0500
    gPool8p40_pool40_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0505 : BasePool := (.node gPool8p40_pool40_part_0497
    gPool8p40_pool40_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0506 : BasePool := (.node gPool8p40_pool40_part_0490
    gPool8p40_pool40_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0507 : BasePool := (.node gPool8p40_pool40_part_0475
    gPool8p40_pool40_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0508 : BasePool := (.node gPool8p40_pool40_part_0444
    gPool8p40_pool40_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0509 : BasePool := (.node gPool8p40_pool40_part_0381
    gPool8p40_pool40_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p40_pool40_part_0510 : BasePool := (.node gPool8p40_pool40_part_0254
    gPool8p40_pool40_part_0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool8p40_pool40_part_0510

theorem pool40_ok : poolValid 23 29 dirs23 dirs29 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
